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


def build(source, lake_dir, cache, output, jobs=4):
    start = time.monotonic()
    source, lake_dir, cache, output = (Path(p).resolve() for p in (source, lake_dir, cache, output))
    cache.mkdir(parents=True, exist_ok=True)
    prefix = Path(subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'], cwd=lake_dir, text=True).strip())
    lean, leanc = prefix/'bin/lean', prefix/'bin/leanc'
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    def generate(src, target, root):
        command = ['lake', 'env', 'lean', '--root='+str(root), '-c', str(target), str(src)]
        with target.with_suffix('.log').open('w') as log:
            subprocess.run(command, cwd=lake_dir, stdout=log, stderr=subprocess.STDOUT, check=True)
    root_c = cache/'Diagnostic.c'
    generate(source, root_c, source.parent)
    texts, initializers = {}, {}
    def register(path):
        text = path.read_text()
        texts[path] = text
        for name in DEF.findall(text):
            initializers[name] = path
    # Keep package-prefixed and directly compiled copies as distinct C files.
    for directory in [lake_dir/'.lake', cache]:
        for path in directory.rglob('*.c'):
            register(path)
    register(root_c)
    local = {'initialize_'+'.'.join(p.relative_to(ROOT).with_suffix('').parts).replace('.', '_'): p
             for p in (ROOT/'LeanQEC').rglob('*.lean')}
    needed, regenerated = set(), {}
    def visit(path):
        if path in needed:
            return
        needed.add(path)
        for name in CALL.findall(texts[path]):
            if BUILTIN.match(name):
                continue
            plain = re.sub(r'^(runtime_|meta_)', '', name)
            if plain in local and plain not in regenerated:
                # Never silently reuse C generated from an earlier project edit.
                target = cache/(plain+'.c')
                generate(local[plain], target, ROOT)
                register(target)
                regenerated[plain] = dict(source=str(local[plain]),
                    source_sha256=hashlib.sha256(local[plain].read_bytes()).hexdigest())
            if name not in initializers:
                raise RuntimeError('Missing cached C initializer: '+name)
            visit(initializers[name])
    visit(root_c)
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
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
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
                    executable=str(output), executable_sha256=hashlib.sha256(output.read_bytes()).hexdigest(),
                    flags=['-O3'], modules=entries, local_sources=regenerated,
                    builder_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), link_command=command,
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
