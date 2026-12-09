#!/usr/bin/env python3
"""Exercise captured saved positional delivery and its namespace boundary."""

import runpy
import sys
import tempfile
from pathlib import Path

POWER = runpy.run_path(str(Path(__file__).with_name('check-python-integer-power.py')))

LEAN = r'''
private def savedEvidence (source : Source.Module) (placement : String) (extras : Bindings)
    (entries : List Core.Module.Dictionary.NamespaceEntry) (status : String)
    (calls : List String) (integers : List Int) (allocations : Nat) (caught : Nat) : Bool := Id.run do
  let .ok compiled := Run.compile source | return false
  let (object, heap) := argumentHeap.allocate (Core.Closure.namespaceDictionaryData entries)
  let base := initial placement
  let space := { base with moduleGlobals := extras ++ base.moduleGlobals }
  let reached := Seeded.runWithFrameBuiltins space compiled heap ⟨object.address⟩
  let actual := match reached.completion with
    | .ok () => "normal"
    | .error (.raised (.runtime .notCallable)) => "TypeError"
    | .error (.raised error) => raised error
    | .error .unsupported => "unsupported"
    | _ => "unexpected completion"
  return actual == status && reached.calls.map (·.callee) == calls &&
    reached.calls.filterMap (fun event => match event.observation.result with
      | .ok (.int value) => some value | _ => none) == integers &&
    reached.calls.countP (·.observation.caught.isSome) == caught && reached.heap.next == heap.next + allocations &&
    reached.heap.namespaceDictionaryEntries? ⟨object.address⟩ == some entries && reached.heap.globalWrites.isEmpty &&
    reached.residual.builtins == space.builtins && (reached.heap.contents 0).map Seeded.seededValue == some (.int 23)
'''


def check(source, guards):
    numeric = POWER['NUMERIC']
    prelude = POWER['POWER_PRELUDE'] + numeric['ARGUMENT_LEAN'] + POWER['POWER_LEAN'] + POWER['CAPTURE_LEAN']
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / 'Fixture.py'
        emitted = path.with_suffix('.lean')
        numeric['INTAKE']['emit'](path, emitted, source)
        numeric['INTAKE']['check_lean'](emitted, prelude + LEAN + '\n'.join(guards),
                                       extra_imports=numeric['SUITE']['IMPORTS'])


def main():
    scalar = 'def f(a=11):\n    return a\n___assertEqual(f(*()), 11)\n___assertEqual(f(*(22,)), 22)\n'
    check(scalar, [
        '#guard powerPrefixParity pythonSource',
        '#guard savedEvidence pythonSource "legacy_builtin" [] [] "NameError:___assertEqual" [] [] 0 0',
        '#guard savedEvidence pythonSource "legacy_preamble" [] [] "normal" ["f", "___assertEqual", "f", "___assertEqual"] [11,22] 0 0',
        '#guard savedEvidence pythonSource "legacy_preamble" [("___assertEqual", .int 0)] [] "TypeError" ["f", "___assertEqual"] [11] 0 0',
    ])
    tuples = ('def g(a, b=2, c=3):\n    return (a,b,c)\n___assertEqual(g(11), (11,2,3))\n'
              '___assertEqual(g(*(11,22)), (11,22,3))\n___assertRaises(TypeError, g)\n')
    two = '["g", "___assertEqual", "g", "___assertEqual"]'
    check(tuples, [
        '#guard powerPrefixParity pythonSource',
        '#guard savedEvidence pythonSource "legacy_builtin" [] [] "NameError:___assertEqual" [] [] 0 0',
        f'#guard savedEvidence pythonSource "legacy_preamble" [] [] "NameError:TypeError" {two} [] 2 0',
        f'#guard savedEvidence pythonSource "legacy_preamble" [] [(Core.Closure.Class.attributeKey "TypeError", .buildClass)] "unsupported" {two} [] 2 0',
        '#guard savedEvidence pythonSource "legacy_preamble" [("TypeError", .exceptionClass .typeError)] [] "normal" '
        '["g", "___assertEqual", "g", "___assertEqual", "___assertRaises"] [] 2 1',
    ])

    def equal(left, right):
        assert left == right

    def raises(kind, callback):
        try:
            callback()
        except kind:
            return
        raise AssertionError('callback completed')

    cpython = POWER['NUMERIC']['cpython']
    assert cpython(scalar, {}, {})[0] == 'NameError:___assertEqual'
    assert cpython(scalar, {}, {'___assertEqual': equal})[0] == 'normal'
    assert cpython(scalar, {}, {'___assertEqual': 0})[0] == 'TypeError'
    preamble = {'___assertEqual': equal, '___assertRaises': raises}
    assert cpython(tuples, {}, preamble)[0] == 'NameError:TypeError'
    assert cpython(tuples, {}, dict(preamble, TypeError=TypeError))[0] == 'normal'
    print('captured saved positionals: scalar/default/spread, tuple continuity, class lookup and genuine arity catch')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    main()
