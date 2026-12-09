module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.FloatEq.Observation.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.FloatEq.Observation.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.HostFloatEqChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def host : Lowering.Resolve.Profile := { host := [.floatEq] }
private def code := "out = _floateq(0.0, -0.0)\n"

#guard match runUtf8WithQuotedDefaults file code.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "_floateq")))) => true
  | _ => false

#guard match runUtf8WithQuotedDefaults file code.toUTF8 host with
  | .ok (.ok p _) => p.exports.lookup "out" == some (.scalar (.bool true))
  | _ => false

#guard match runUtf8WithQuotedDefaults file
    ("def _floateq(a, b): return 10\n" ++ code).toUTF8 host with
  | .ok (.ok p _) => p.exports.lookup "out" == some (.scalar (.int 10))
  | _ => false

#guard match runUtf8WithQuotedDefaults file
    "def f(_floateq): return _floateq\nout = f(12)\n".toUTF8 host with
  | .ok (.ok p _) => p.exports.lookup "out" == some (.scalar (.int 12))
  | _ => false

private def producer : Loader.ConfiguredEntry :=
  ⟨⟨"def test(a): return _floateq(a, 1.0)\n".toUTF8, []⟩, host⟩
private def consumer (code : String) : Loader.ConfiguredEntry :=
  ⟨⟨("load(\"float-tests.star\", \"test\")\n" ++ code).toUTF8, [("float-tests.star", 0)]⟩, {}⟩

-- A linked function retains the capability it was resolved with, but the
-- importer does not receive any new predeclared names.
#guard match Loader.prepareConfigured file #[producer, consumer "out = test(1.0)\n"] with
  | .ok graph => match graph.load 1 with
    | .ok p _ => p.exports.lookup "out" == some (.scalar (.bool true))
    | _ => false
  | _ => false

#guard match Loader.prepareConfigured file #[producer, consumer code] with
  | .error (.intake 1 (.validation (.expression (.lexical (.undefinedName "_floateq"))))) => true
  | _ => false

private def nonfinite : Array (UInt64 × UInt64 × Bool) := #[
  (0, 0x8000000000000000, true),
  (0, 0x8000000000000001, false),
  (0x7fefffffffffffff, 0x7ff0000000000000, true),
  (0xffefffffffffffff, 0xfff0000000000000, true),
  (0x7ff0000000000000, 0x7ff0000000000001, false),
  (0x7ff0000000000001, 0xfff8000000000000, true),
  (0, 0xffffffffffffffff, false)]

#guard nonfinite.all fun (left, right, expected) => Builtins.FloatEq.compareBits left right == expected

#guard match runUtf8WithQuotedDefaults file "out = _floateq(1.0, 1)\n".toUTF8 host with
  | .ok (.error (.runtime error) _) =>
    Builtins.FloatEq.errorText? error == some "floateq: for parameter 2: got int, want float"
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.HostFloatEqChecks
