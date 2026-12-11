"""Check Rust 1.85.0 Edition 2024 phase and written macro-statement boundaries."""

import os
import subprocess
import tempfile

RUSTC = ['rustc', '+1.85.0']
PHASES = ['-Zparse-crate-root-only', '-Zno-analysis', '--emit=metadata']
UNIT_MACRO = 'macro_rules! m { () => { () }; (z) => { () } } '
VALUE_MACRO = 'macro_rules! m { () => { 1u8 } } '
CASES = [
    ('mixed block', UNIT_MACRO + 'fn f() -> u8 { let x = 1; '
     '#[allow(dead_code)] pub struct S; enum E { A } use core::option::Option; '
     'fn g() { (); () } unsafe extern "C" { fn h(); } '
     '#[allow(unused)] m!(); m![z]; m!{}; m!{} x }', '111'),
    ('raw macro head', 'macro_rules! r#fn { () => {} } fn f() { r#fn!{} }', '111'),
    ('malformed declaration', 'fn f() { struct ; let x = 1; }', '000'),
    ('malformed macro', 'fn f() { m!; let x = 1; }', '000'),
    ('missing bracket semicolon before sibling', VALUE_MACRO + 'fn f() { m![] 1 }', '000'),
    ('visibility does not decorate invocation', UNIT_MACRO + 'fn f() { pub m!{} }', '000'),
    ('paren expression tail (excluded)', VALUE_MACRO + 'fn f() -> u8 { m!() }', '111'),
    ('bracket expression tail (excluded)', VALUE_MACRO + 'fn f() -> u8 { m![] }', '111'),
    ('paren expression continuation (excluded)', VALUE_MACRO + 'fn f() -> u8 { m!() + 1 }', '111'),
    ('brace postfix expression (excluded)', VALUE_MACRO + 'fn f() -> u8 { m!{}.count_ones() as u8 }', '111'),
    ('brace followed by unary plus (invalid)', VALUE_MACRO + 'fn f() -> u8 { m!{} + 1 }', '000'),
    ('unresolved invocation', 'fn f() { m!{} }', '100'),
    ('valid deeper selected declaration (excluded)', 'fn f() { fn g() { struct S; } }', '111'),
    ('inner attribute and module (excluded)', 'fn f() { #![allow(unused)] mod q {} }', '111'),
    ('local extern function (excluded)', 'fn f() { extern "C" fn g() {} }', '111'),
]


def invoke(source, phase, directory):
    env = os.environ.copy()
    env.pop('RUSTC_BOOTSTRAP', None)
    if phase.startswith('-Z'):
        env['RUSTC_BOOTSTRAP'] = '1'
    command = RUSTC + ['--edition=2024', '--crate-type=lib', '-Aunused', phase, '-']
    return subprocess.run(command, input=source, text=True, capture_output=True,
                          cwd=directory, env=env)


def main():
    version = subprocess.check_output(RUSTC + ['-vV'], text=True)
    assert 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688' in version
    print(version, end='')
    with tempfile.TemporaryDirectory() as directory:
        for name, source, expected in CASES:
            results = [invoke(source, phase, directory) for phase in PHASES]
            actual = ''.join('1' if result.returncode == 0 else '0' for result in results)
            print(name, actual, [result.stderr.splitlines()[0] for result in results if result.returncode])
            assert actual == expected, (name, actual, expected)
        result = invoke('fn f() { m!{}; m!{} m!(); m![]; m!() }', '-Zunpretty=ast-tree', directory)
        assert result.returncode == 0, result.stderr
        tags = [line.strip() for line in result.stdout.splitlines() if 'style:' in line]
        assert tags == ['style: Semicolon,', 'style: Braces,', 'style: Semicolon,', 'style: Semicolon,']
        assert result.stdout.count('MacCallStmt {') == 4
        assert result.stdout.count('kind: MacCall(') == 5
        postfix = invoke('fn f() { m!{}? }', '-Zunpretty=ast-tree', directory)
        assert postfix.returncode == 0 and 'kind: Try(' in postfix.stdout
        assert 'MacCallStmt {' not in postfix.stdout
        print('AST: four macro statements, one macro expression tail; brace ? is an expression')


if __name__ == '__main__':
    main()
