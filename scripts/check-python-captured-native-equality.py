#!/usr/bin/env python3
"""Check lookup, operand order, and receipts for captured numeric helper calls."""

import runpy
import sys
import tempfile
from pathlib import Path

POWER = runpy.run_path(str(Path(__file__).with_name('check-python-integer-power.py')))

LEAN = r'''
private def nativeEvidence (source : Source.Module) (entry : String)
    (entries : List Core.Module.Dictionary.NamespaceEntry) (bindings : Bindings)
    (status : String) (receipts : List (String × Result)) : Bool := Id.run do
  let .ok compiled := Compile.ModuleEntry.Functions.Run.compile source | return false
  let (object, heap) := argumentHeap.allocate (Core.Closure.namespaceDictionaryData entries)
  let space := initial entry
  let result := Seeded.runWithFrameBuiltins space compiled heap ⟨object.address⟩
  let actual := match result.completion with
    | .ok () => "normal"
    | .error (.raised (.runtime .notCallable)) => "TypeError"
    | .error (.raised (.assertionError (.integerPair left right))) => s!"AssertionError:{left}:{right}"
    | .error (.raised error) => raised error
    | .error .unsupported => "unsupported"
    | _ => "unexpected completion"
  return actual == status && result.calls.map (fun call => (call.callee, call.observation.result)) == receipts &&
    result.calls.all (fun call => call.observation.caught.isNone) && result.heap.next == heap.next &&
    result.heap.namespaceDictionaryEntries? ⟨object.address⟩ == some entries &&
    result.heap.globalWrites.isEmpty && (result.heap.contents 0).map Seeded.seededValue == some (.int 23) &&
    result.residual.moduleGlobals == bindings ++ space.moduleGlobals && result.residual.builtins == space.builtins
'''


def main(paths):
    numeric = POWER['NUMERIC']
    prelude = POWER['POWER_PRELUDE'] + numeric['ARGUMENT_LEAN'] + POWER['POWER_LEAN'] + POWER['CAPTURE_LEAN']
    old, new = paths
    source = 'marker = 7\n___assertEqual(1, rhs)\ntail = 9\n'
    guards = [
        '#guard powerPrefixParity pythonSource',
        '#guard ordinaryArguments pythonSource "NameError:___assertEqual" [("marker", some (.int 7)), ("tail", none)]',
        '#guard nativeEvidence pythonSource "legacy_builtin" [] [("marker", .int 7)] "NameError:___assertEqual" []',
        '#guard nativeEvidence pythonSource "legacy_preamble" [] [("marker", .int 7)] "NameError:rhs" []',
        '#guard nativeEvidence pythonSource "legacy_preamble" [(Core.Closure.Class.attributeKey "rhs", .atom (.int 1))] [("tail", .int 9), ("marker", .int 7)] "normal" [("___assertEqual", .ok .none)]',
        '#guard nativeEvidence pythonSource "legacy_preamble" [(Core.Closure.Class.attributeKey "rhs", .atom (.int 2))] [("marker", .int 7)] "AssertionError:1:2" [("___assertEqual", .error (.raised (.assertionError (.integerPair 1 2))))]',
        '#guard nativeEvidence pythonSource "legacy_builtin" [(Core.Closure.Class.attributeKey "___assertEqual", .atom (.int 0))] [("marker", .int 7)] "NameError:rhs" []',
        '#guard nativeEvidence pythonSource "legacy_builtin" [(Core.Closure.Class.attributeKey "___assertEqual", .atom (.int 0)), (Core.Closure.Class.attributeKey "rhs", .atom (.int 1))] [("marker", .int 7)] "TypeError" [("___assertEqual", .error (.raised (.runtime .notCallable)))]',
        '#guard nativeEvidence pythonSource "legacy_preamble" [(Core.Closure.Class.attributeKey "rhs", .buildClass)] [("marker", .int 7)] "unsupported" []',
    ]
    numeric['INTAKE']['emit'](old, new, source)
    numeric['INTAKE']['check_lean'](new, prelude + LEAN + '\n'.join(guards), extra_imports=numeric['SUITE']['IMPORTS'])

    calls = []

    def equal(left, right):
        calls.append((left, right))
        assert left == right, (left, right)

    for capture, module, expected, trace in (
        ({}, {}, 'NameError:___assertEqual', []),
        ({}, {'___assertEqual': equal}, 'NameError:rhs', []),
        ({'rhs': 1}, {'___assertEqual': equal}, 'normal', [(1, 1)]),
        ({'rhs': 2}, {'___assertEqual': equal}, 'AssertionError:pair:1:2', [(1, 2)]),
        ({'___assertEqual': 0}, {}, 'NameError:rhs', []),
        ({'___assertEqual': 0, 'rhs': 1}, {}, 'TypeError', []),
    ):
        calls.clear()
        completion, residual = numeric['cpython'](source, capture, module)
        assert completion == expected, completion
        assert residual == {**module, 'marker': 7, **({'tail': 9} if expected == 'normal' else {})}
        assert calls == trace
    print('captured native equality: checked lookup order, actual operands, receipts, heap and residual state')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / 'Fixture.py'
        main((source, source.with_suffix('.lean')))
