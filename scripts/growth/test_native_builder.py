"""Regression checks for compiler mangling and code/workspace receipt separation."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import build_native


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake-dir', type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        index = build_native.project_initializers(args.lake_dir.resolve(), Path(directory))
        plain = 'initialize_LeanQEC_Classical__EC_Basic'
        packaged = 'initialize_LeanQEC_LeanQEC_Classical__EC_Basic'
        assert index[plain]['module'] == index[packaged]['module'] == 'LeanQEC.Classical_EC.Basic'
        assert index[plain]['setup'] is None
        assert index[packaged]['setup'].is_file()
        assert index[packaged]['package'] == 'LeanQEC'
        print('PASS: compiler-derived package prefix and escaped underscore; setup retained')
    with tempfile.TemporaryDirectory() as directory:
        fixture = Path(directory)/'HugeLiteral.c'
        with fixture.open('w') as stream:
            stream.write('// Module: LeanQEC.ScannerTest\n')
            stream.write('x' * (2 * 1024 * 1024) + '\n')
            stream.write('LEAN_EXPORT lean_object* initialize_Test(uint8_t builtin) {\n')
            stream.write('res = initialize_Dependency(builtin);\n')
        assert build_native.scan_c_initializers(fixture) == (
            'LeanQEC.ScannerTest', ['initialize_Test'], ['initialize_Dependency'])
        print('PASS: initializer index survives a multi-megabyte literal line')
    saved_root = build_native.ROOT
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        def git(*args):
            subprocess.run(['git', '-C', str(root), *args], check=True, capture_output=True)
        git('init')
        (root/'LeanQEC').mkdir()
        (root/'LeanQEC/Example.lean').write_text('def value := 1\n')
        git('add', '.')
        git('-c', 'user.name=Receipt Test', '-c', 'user.email=test@example.invalid',
            'commit', '-m', 'fixture')
        try:
            build_native.ROOT = root
            lake = root/'lake-checkout'
            lake.mkdir()
            source = root/'LeanQEC/Example.lean'
            try:
                build_native.verify_project_source(source, lake)
            except RuntimeError as exc:
                assert 'Missing' in str(exc)
            else:
                raise AssertionError('missing source counterpart accepted')
            (lake/'LeanQEC').mkdir()
            counterpart = lake/'LeanQEC/Example.lean'
            counterpart.write_text('def value := 2\n')
            try:
                build_native.verify_project_source(source, lake)
            except RuntimeError as exc:
                assert 'differs' in str(exc)
            else:
                raise AssertionError('different source counterpart accepted')
            counterpart.write_bytes(source.read_bytes())
            assert build_native.verify_project_source(source, lake) == counterpart
            print('PASS: missing/mismatched source counterparts fail; exact counterpart passes')
            assert not build_native.repository_state()['source_dirty']
            (root/'reports').mkdir()
            (root/'reports/run.log').write_text('diagnostic\n')
            state = build_native.repository_state()
            assert state['workspace_dirty'] and not state['source_dirty']
            (root/'LeanQEC/New.lean').write_text('def another := 2\n')
            assert build_native.repository_state()['source_dirty']
            (root/'LeanQEC/New.lean').unlink()
            (root/'LeanQEC/Example.lean').write_text('def value := 3\n')
            assert build_native.repository_state()['source_dirty']
        finally:
            build_native.ROOT = saved_root
        print('PASS: receipts distinguish generated reports, untracked source, and modified source')

if __name__ == '__main__':
    main()
