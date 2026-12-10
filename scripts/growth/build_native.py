"""Compile a Lean diagnostic and its actual cached C import closure, without running it.

The lake directory must contain compatible compiled imports. Missing local project C
modules are regenerated from source; cached package C modules keep their package names.
No Lean/C source is rewritten and no missing initializer is stubbed out.
"""
import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
DEF = re.compile(r'lean_object\* ((?:runtime_|meta_)?initialize_\w+)\(uint8_t builtin\) \{')
CALL = re.compile(r'res = ((?:runtime_|meta_)?initialize_\w+)\(builtin\)')
BUILTIN = re.compile(r'(?:(?:runtime|meta)_)?initialize_(?:Init|Lean|Std|Lake)(?:_|$)')


SOURCE_SCOPE = ['LeanQEC', 'scripts/growth', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']


def repository_state():
    def git(*args):
        return subprocess.check_output(['git', '-C', str(ROOT), *args], text=True).strip()
    source_status = git('status', '--porcelain', '--untracked-files=all', '--', *SOURCE_SCOPE)
    workspace_status = git('status', '--porcelain', '--untracked-files=normal')
    return dict(commit=git('rev-parse', 'HEAD'), source_scope=SOURCE_SCOPE,
                source_dirty=bool(source_status), source_status=source_status.splitlines(),
                workspace_dirty=bool(workspace_status), workspace_status=workspace_status.splitlines())


def scan_c_initializers(path):
    """Read generated C in bounded line segments, including huge literal lines."""
    module, definitions, calls = None, [], []
    with path.open() as stream:
        # Initializer declarations/calls occupy short lines in Lean-generated C.
        # Literal-array lines can be gigabytes and must never be read wholesale.
        for segment in iter(lambda: stream.readline(65536), ''):
            if module is None:
                header = re.match(r'// Module: (\S+)', segment)
                if header:
                    module = header[1]
            definitions.extend(DEF.findall(segment))
            calls.extend(CALL.findall(segment))
    return module, definitions, calls


def file_sha256(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


def verify_project_source(source, lake_dir):
    counterpart = lake_dir/source.relative_to(ROOT)
    if not counterpart.is_file():
        raise RuntimeError('Missing project source in Lake checkout: '+str(counterpart))
    if source.read_bytes() != counterpart.read_bytes():
        raise RuntimeError('Project source differs between checkouts: '+str(source))
    return counterpart


def project_initializers(lake_dir, cache):
    """Ask this Lean compiler for exact names, including package/underscore mangling."""
    entries = {}
    for src in (ROOT/'LeanQEC').rglob('*.lean'):
        module = '.'.join(src.relative_to(ROOT).with_suffix('').parts)
        entries[module+'|'] = dict(module=module, source=src, setup=None, package=None)
        setup = lake_dir/'.lake/build/ir'/src.relative_to(ROOT).with_suffix('.setup.json')
        if setup.exists():
            metadata = json.loads(setup.read_text())
            if metadata['name'] != module:
                raise RuntimeError('Setup module name mismatch: '+str(setup))
            if metadata.get('package'):
                package = metadata['package']
                entries[module+'|'+package] = dict(module=module, source=src, setup=setup, package=package)
    helper = cache/'InitializerNames.lean'
    helper.write_text("""import Lean.Compiler.NameMangling
open Lean
def main (args : List String) : IO Unit := do
  for arg in args do
    match arg.splitOn \"|\" with
    | [mod, pkg] =>
      let name := mkModuleInitializationFunctionName mod.toName
        (if pkg.isEmpty then none else some pkg)
      IO.println (arg ++ \"|\" ++ name)
    | _ => throw (IO.userError \"invalid module/package pair\")
""")
    result = subprocess.check_output(['lake', 'env', 'lean', '--run', str(helper), *sorted(entries)],
                                     cwd=lake_dir, text=True)
    index = {}
    for line in result.splitlines():
        module, package, name = line.split('|')
        index[name] = entries[module+'|'+package]
    if len(index) != len(entries):
        raise RuntimeError('Initializer index is incomplete or ambiguous')
    return index


def build(source, lake_dir, cache, output, jobs=4):
    start = time.monotonic()
    source_state = repository_state()
    builder_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    source, lake_dir, cache, output = (Path(p).resolve() for p in (source, lake_dir, cache, output))
    cache.mkdir(parents=True, exist_ok=True)
    prefix = Path(subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'], cwd=lake_dir, text=True).strip())
    lean, leanc = prefix/'bin/lean', prefix/'bin/leanc'
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    def generate(src, target, root, setup=None):
        command = ['lake', 'env', 'lean', '--root='+str(root), '-c', str(target), str(src)]
        if setup is not None:
            command.extend(['--setup='+str(setup)])
        with target.with_suffix('.log').open('w') as log:
            subprocess.run(command, cwd=lake_dir, stdout=log, stderr=subprocess.STDOUT, check=True)
    root_c = cache/'Diagnostic.c'
    generate(source, root_c, source.parent)
    dependencies, initializers, module_names = {}, {}, {}
    def register(path, overwrite=True):
        module, definitions, calls = scan_c_initializers(path)
        dependencies[path] = calls
        module_names[path] = module
        for name in definitions:
            if overwrite or name not in initializers:
                initializers[name] = path
    # Keep package-prefixed and directly compiled copies as distinct C files.
    for directory in [lake_dir/'.lake', cache]:
        for path in directory.rglob('*.c'):
            register(path, overwrite=False)
    register(root_c)
    local = project_initializers(lake_dir, cache)
    needed, regenerated = set(), {}
    def visit(path):
        if path in needed:
            return
        needed.add(path)
        for name in dependencies[path]:
            if BUILTIN.match(name):
                continue
            plain = re.sub(r'^(runtime_|meta_)', '', name)
            if plain in local and plain not in regenerated:
                # Never silently reuse C generated from an earlier project edit.
                entry = local[plain]
                counterpart = verify_project_source(entry['source'], lake_dir)
                target = cache/(plain+'.c')
                generate(entry['source'], target, ROOT, entry['setup'])
                register(target)
                imported = lake_dir/'.lake/build/lib/lean'/Path(*entry['module'].split('.'))
                artifacts = {str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()
                             for suffix in ['.olean', '.ir']
                             if (artifact := imported.with_suffix(suffix)).exists()}
                regenerated[plain] = dict(module=entry['module'], package=entry['package'], generated_c=str(target),
                    source=str(entry['source']), lake_source=str(counterpart),
                    lake_source_sha256=file_sha256(counterpart),
                    source_sha256=hashlib.sha256(entry['source'].read_bytes()).hexdigest(),
                    setup=str(entry['setup']) if entry['setup'] else None,
                    setup_sha256=hashlib.sha256(entry['setup'].read_bytes()).hexdigest() if entry['setup'] else None,
                    imported_artifacts=artifacts)
            if name not in initializers:
                raise RuntimeError('Missing cached C initializer: '+name)
            visit(initializers[name])
    visit(root_c)
    project_c = {p for p in needed if (module_names[p] or '').startswith('LeanQEC.')}
    fresh_c = {Path(entry['generated_c']) for entry in regenerated.values()}
    if project_c != fresh_c:
        raise RuntimeError('Project C regeneration coverage mismatch: '+str(project_c ^ fresh_c))
    objects = cache/'objects'
    objects.mkdir(exist_ok=True)
    stamp = objects/'toolchain.json'
    identity = dict(version=version, compiler=str(leanc), flags=['-O3'])
    if stamp.exists():
        if json.loads(stamp.read_text()) != identity:
            raise RuntimeError('Object cache toolchain differs; use a fresh cache')
    elif any(objects.glob('*.o')):
        raise RuntimeError('Object cache has no toolchain provenance; use a fresh cache')
    else:
        stamp.write_text(json.dumps(identity, indent=2)+'\n')
    def compile_one(path):
        digest = file_sha256(path)
        obj = objects/(digest+'.o')
        if not obj.exists():
            temp = obj.with_suffix('.tmp.o')
            with obj.with_suffix('.log').open('w') as log:
                subprocess.run([str(leanc), '-c', '-O3', str(path), '-o', str(temp)],
                               stdout=log, stderr=subprocess.STDOUT, check=True)
            temp.rename(obj)
        return dict(source=str(path), sha256=digest, object=str(obj))
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        entries = []
        for i, entry in enumerate(pool.map(compile_one, sorted(needed)), 1):
            entries.append(entry)
            if i % 100 == 0:
                print(f'compiled {i}/{len(needed)}', flush=True)
    response = cache/'link-objects.rsp'
    response.write_text('\n'.join(json.dumps(e['object']) for e in entries)+'\n')
    command = [str(leanc), '-O3', '-o', str(output), '@'+str(response), '-lLake']
    with (cache/'link.log').open('w') as log:
        subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=True)
    manifest = dict(lean=version, source=str(source), source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                    executable=str(output), executable_sha256=file_sha256(output),
                    flags=['-O3'], modules=entries, local_sources=regenerated,
                    builder_sha256=builder_sha, repository_start=source_state, repository_end=repository_state(), link_command=command,
                    build_wall_seconds=time.monotonic()-start, executed=False)
    (cache/'native-build.json').write_text(json.dumps(manifest, indent=2)+'\n')
    print(f'BUILT {output}; not executed', flush=True)
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, required=True)
    parser.add_argument('--lake-dir', type=Path, required=True)
    parser.add_argument('--cache', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('jobs must be positive')
    build(args.source, args.lake_dir, args.cache, args.output, args.jobs)

if __name__ == '__main__':
    main()
