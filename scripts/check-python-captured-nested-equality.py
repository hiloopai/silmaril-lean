#!/usr/bin/env python3
"""Check captured nested equality on a live module overlay and heap."""

import runpy
import sys
import tempfile
from pathlib import Path

POWER = runpy.run_path(str(Path(__file__).with_name('check-python-integer-power.py')))

LEAN = r'''
private def nestedEvidence (source : Source.Module) (entry : String)
    (entries : List Core.Module.Dictionary.NamespaceEntry) (status : String)
    (receipts : List String) (globals : List (String × Option Value)) (allocations : Nat) : Bool := Id.run do
  let .ok compiled := Compile.ModuleEntry.Functions.Run.compile source | return false
  let (object, heap) := argumentHeap.allocate (Core.Closure.namespaceDictionaryData entries)
  let space := initial entry
  let result := Seeded.runWithFrameBuiltins space compiled heap ⟨object.address⟩
  let actual := match result.completion with
    | .ok () => "normal"
    | .error (.raised (.runtime .notCallable)) => "TypeError"
    | .error (.raised error) => raised error
    | .error .unsupported => "unsupported"
    | _ => "unexpected completion"
  return actual == status && result.calls.map (·.callee) == receipts &&
    result.calls.all (fun call => call.observation.caught.isNone) && result.heap.next == heap.next + allocations &&
    result.heap.namespaceDictionaryEntries? ⟨object.address⟩ == some entries &&
    result.heap.globalWrites.isEmpty && result.residual.builtins == space.builtins &&
    globals.all (fun (key, value) => Core.Module.SeededCall.lookupBinding result.residual.moduleGlobals key == value)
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
    source = ('marker = 1\ndef f():\n    global marker\n    global ___assertEqual\n'
              '    marker = 2\n    ___assertEqual = 0\n    return rhs\n'
              '___assertEqual(f(), 7)\ntail = 9\n')
    check(source, [
        '#guard nestedEvidence pythonSource "legacy_builtin" [] "NameError:___assertEqual" [] [("marker", some (.int 1)), ("tail", none)] 0',
        '#guard nestedEvidence pythonSource "legacy_preamble" [] "NameError:rhs" ["f"] [("marker", some (.int 2)), ("___assertEqual", some (.int 0)), ("tail", none)] 0',
        '#guard nestedEvidence pythonSource "legacy_preamble" [(Core.Closure.Class.attributeKey "rhs", .atom (.int 7))] "normal" ["f", "___assertEqual"] [("marker", some (.int 2)), ("___assertEqual", some (.int 0)), ("tail", some (.int 9))] 0',
        '#guard nestedEvidence pythonSource "legacy_builtin" [(Core.Closure.Class.attributeKey "___assertEqual", .atom (.int 0)), (Core.Closure.Class.attributeKey "rhs", .atom (.int 7))] "TypeError" ["f", "___assertEqual"] [("marker", some (.int 2)), ("tail", none)] 0',
        '#guard nestedEvidence pythonSource "legacy_preamble" [(Core.Closure.Class.attributeKey "rhs", .buildClass)] "unsupported" ["f"] [("marker", some (.int 2)), ("tail", none)] 0',
    ])
    keys = 'o = {"a": "first", "b": "second"}\n___assertEqual(o.keys(), {"a", "b"})\ntail = 9\n'
    check(keys, [
        '#guard nestedEvidence pythonSource "legacy_builtin" [] "NameError:___assertEqual" [] [("tail", none)] 1',
        '#guard nestedEvidence pythonSource "legacy_preamble" [] "normal" ["o.keys", "___assertEqual"] [("tail", some (.int 9))] 3',
    ])
    check('___assertEqual(missing(), 7)\n', [
        '#guard nestedEvidence pythonSource "legacy_preamble" [] "NameError:missing" [] [] 0',
    ])
    calls = []

    def equal(left, right):
        calls.append((left, right))
        assert left == right

    for captured, globals_, expected, marker, seen in (
        ({}, {}, 'NameError:___assertEqual', 1, []),
        ({}, {'___assertEqual': equal}, 'NameError:rhs', 2, []),
        ({'rhs': 7}, {'___assertEqual': equal}, 'normal', 2, [(7, 7)]),
        ({'___assertEqual': 0, 'rhs': 7}, {}, 'TypeError', 2, []),
    ):
        calls.clear()
        completion, residual = POWER['NUMERIC']['cpython'](source, captured, globals_)
        assert completion == expected and residual['marker'] == marker and calls == seen
    print('captured nested equality: live lookup, argument effects and receipts, noncallable shadow and fresh keys/set')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    main()
