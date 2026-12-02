"""Probe the Rust 1.85.0 Edition 2024 free type-alias boundary."""

import os
import subprocess
import tempfile

RUSTC = ['rustc', '+1.85.0']
PHASES = ['-Zparse-crate-root-only', '-Zno-analysis', '--emit=metadata']
MIXED = ('type A=(); mod m { struct S; mod n { #[a] pub type r#type=&u8; } '
         'trait T { type B; } } struct Z;  ')
CASES = [
    ('exact mixed grouped fixture, unresolved attribute', MIXED, '100', 'cannot find attribute'),
    ('stable mixed, built-in attribute and explicit lifetime',
     MIXED.replace('[a]', '[allow(dead_code)]').replace('=&u8', "=&'static u8"), '111', None),
    ('plain reference needs lifetime later', 'type A=&u8;', '100', 'E0106'),
    ('raw keyword macro', 'macro_rules! r#type { () => {} } r#type!{}', '111', None),
    ('committed alias keyword', 'type!{}', '000', 'expected identifier'),
    ('missing equals/body', 'type A; struct S;', '100', 'free type alias without body'),
    ('empty RHS', 'type A=; struct S;', '000', 'expected type'),
    ('double equals', 'type A==u8;', '000', 'unexpected `==`'),
    ('missing nested semicolon', 'mod m {type A=() }', '000', None),
    ('stable generic residual', "type A<'a,T> = &'a T;", '111', None),
    ('stable generic default residual', 'type A<T = u8> = T;', '111', None),
    ('stable pre-equals where residual', 'type A<T> where T: Copy = T;', '111', None),
    ('post-type where not stable free alias syntax', 'type A<T> = T where T: Copy;', '100',
     'where clauses are not allowed after the type for type aliases'),
    ('colon bounds not free alias syntax', 'type A: Copy = u8;', '100', 'bounds on `type`s in this context'),
    ('associated required/definition are different productions',
     'trait D { type A; } struct S; impl D for S { type A = u8; }', '111', None),
    ('associated default is unstable', 'trait D { type A = u8; }', '110', 'E0658'),
    ('foreign opaque type is unstable', 'unsafe extern "C" { type A; }', '110', 'E0658'),
    ('stable local alias not in this entry', 'fn f() { type A = u8; }', '111', None),
]


def main():
    version = subprocess.check_output(RUSTC + ['-vV'], text=True)
    assert 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688' in version
    print(version, end='')
    with tempfile.TemporaryDirectory() as directory:
        for name, source, expected, diagnostic in CASES:
            outputs = []
            for phase in PHASES:
                env = os.environ.copy()
                env.pop('RUSTC_BOOTSTRAP', None)
                if phase.startswith('-Z'):
                    env['RUSTC_BOOTSTRAP'] = '1'
                outputs.append(subprocess.run(
                    RUSTC + ['--edition=2024', '--crate-type=lib', '-Adead_code', phase, '-'],
                    cwd=directory, env=env, input=source, text=True, capture_output=True))
            actual = ''.join('1' if out.returncode == 0 else '0' for out in outputs)
            print(name, actual, [out.stderr.splitlines()[0] for out in outputs if out.returncode])
            assert actual == expected, (name, actual, expected)
            if diagnostic is not None:
                assert diagnostic in outputs[-1].stderr, outputs[-1].stderr


if __name__ == '__main__':
    main()
