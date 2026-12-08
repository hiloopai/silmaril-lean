module

import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Observation.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Observation.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.SequenceAssignmentDiagnosticChecks

open Lists Functions Modules
open Builtins.Catch (errorBytes?)

private def run (source : String) := do
  let parsed ← parseUtf8WithBareTupleValues ⟨.pinnedGo, .pinnedGo, true⟩ source.toUTF8
  pure (Resolve.runModule parsed.toCommands (fun _ => none) {} #[] {host := [.catchError]})

private def test : Bool := Id.run do
  let .ok (.ok (.ok pub state)) := run
    "cells = [0, 9]\ndef fail_nested():\n    cells[0], (x, y), cells[1] = (1, [2], 3)\nmsg = catch(fail_nested)\ndef fail_long():\n    [] = range(1000000000)\nlong = catch(fail_long)\ndef fail_type():\n    x, y = b\"ab\"\nwrong = catch(fail_type)\n" | return false
  let some (.list address) := pub.exports.lookup "cells" | return false
  let msg (s : String) := some (Lists.Value.ofStringBytes s.toUTF8.data)
  return pub.exports.lookup "msg" == msg "too few values to unpack (got 1, want 2)" &&
    pub.exports.lookup "long" == msg "too many values to unpack (got 1000000000, want 0)" &&
    pub.exports.lookup "wrong" == msg "got bytes in sequence assignment" &&
    state.heap[address]? == some ⟨.list [.scalar (.int 1), .scalar (.int 9)], true⟩ && state.iterators.isEmpty

#guard test

#guard (errorBytes? (.unpackTarget (.set 0))).isNone &&
  (errorBytes? (.unpackTarget (.moduleObj 0))).isNone &&
  (errorBytes? (.unpackTarget (.bytesElems #[]))).isNone &&
  (errorBytes? (.unpackArity 2 2)).isNone

#guard match run "x, y = 1\n" with
  | .ok (.ok (.error (.runtime (.unpackTarget (.scalar (.int 1)))) _)) => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.SequenceAssignmentDiagnosticChecks
