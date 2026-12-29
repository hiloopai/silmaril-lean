"""Check selected supertrait shape and contextual Rust 1.85.0 boundaries."""

import os
import subprocess
import tempfile

RUSTC = ['rustc', '+1.85.0']
PHASES = ['-Zparse-crate-root-only', '-Zno-analysis', '--emit=metadata']
MIXED = "#[x] pub trait T<X>: A+Display where X: B { type Y; const N: u8; fn f(); }"
CASES = [
    ('exact fixture (unresolved attr)', MIXED, '100'),
    ('resolved companion', 'pub trait A {} pub trait B {} pub trait Display {} ' + MIXED.replace('[x]', '[allow(dead_code)]'), '111'),
    ('generic parameter categories', "trait A {} trait T<'a, X: Copy, const N: usize>: A + 'a where X: 'a {}", '111'),
    ('written empty bounds and where', 'trait T: where {}', '111'),
    ('trailing plus', 'trait A {} trait T: A + {}', '111'),
    ('bad bound separator', 'trait A {} trait B {} trait T: A + +B { fn f(); }', '000'),
    ('colon is not path separator', 'trait T::A { fn f(); }', '000'),
    ('malformed member', 'trait A {} trait B {} trait T<X>: A where X: B { type Y }', '000'),
    ('stable type and const parameter defaults (excluded)', 'trait T<X = u8, const N: usize = 4>: Copy {}', '111'),
    ('stable lifetime and const arguments (excluded)', "trait A<'a, const N: usize> {} trait T: A<'static, 4> {}", '111'),
    ('stable HRTB (excluded)', "trait A<'a> {} trait T: for<'a> A<'a> {}", '111'),
    ('stable GAT and receiver (excluded)', 'trait T: Copy { type X<U>: Copy; fn f(&self); }', '111'),
    ('stable positive GAT implementation (excluded)',
     'trait T { type X<U>; } struct S; impl T for S { type X<U> = U; }', '111'),
    ('stable qualified type path', 'trait T { type X; } impl T for u8 { type X = u8; } type A = <u8 as T>::X;', '111'),
    ('stable dyn and return impl Trait (excluded)', 'fn f(_: &dyn core::fmt::Debug) -> impl Copy { 0u8 }', '111'),
    ('unstable alias impl Trait (excluded)', 'type A = impl Copy;', '110'),
    ('unstable associated default (excluded)', 'trait T: Copy { type X = u8; }', '110'),
]


def main():
    version = subprocess.check_output(RUSTC + ['-vV'], text=True)
    assert 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688' in version
    print(version, end='')
    with tempfile.TemporaryDirectory() as directory:
        for name, source, expected in CASES:
            results = []
            for phase in PHASES:
                env = os.environ.copy()
                env.pop('RUSTC_BOOTSTRAP', None)
                if phase.startswith('-Z'):
                    env['RUSTC_BOOTSTRAP'] = '1'
                results.append(subprocess.run(RUSTC + ['--edition=2024', '--crate-type=lib', '-Adead_code', phase, '-'],
                                              cwd=directory, env=env, input=source, text=True, capture_output=True))
            actual = ''.join('1' if r.returncode == 0 else '0' for r in results)
            print(name, actual, [r.stderr.splitlines()[0] for r in results if r.returncode])
            assert actual == expected, (name, actual, expected)


if __name__ == '__main__':
    main()
