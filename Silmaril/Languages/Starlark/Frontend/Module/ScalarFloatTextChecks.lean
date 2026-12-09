module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Modules (globalSlot)

private def setup : String := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
"#

/-- Run the same public operations for each source-level binary64 control. -/
public def scalarFloatTextBody : String := r#"
as_str = str(x)
as_repr = repr(x)
as_s = '%s' % x
as_r = '%r' % x
fields = '{0}|{0!s}|{0!r}'.format(x)
low = '%g' % x
up = '%G' % x
"#

public def scalarFloatTextGlobals : List String :=
  ["as_str", "as_repr", "as_s", "as_r", "fields", "low", "up"]

public def scalarFloatTextSuccess : String := setup ++ r#"
negative = str(note(1, -0.0))
integral = repr(note(2, 100000.0))
scientific = note(3, '%(x)s|%(y)r') % note(4, {'x': 1e-5, 'y': 1e6})
raw = ''.join(['%s', 'é'.elems()[0]]) % 1.0
pct_cap = ('a'*65533 + '%r') % 1.0
fmt_cap = '{}{!r}'.format('a'*65533, 1.0)
integer = '%s|%r|%g' % (9007199254740993, 9007199254740993, 9007199254740993)
"#

public def scalarFloatTextSuccessGlobals : List String :=
  ["negative", "integral", "scientific", "raw", "pct_cap", "fmt_cap", "integer"]

/-- `none` records a profile-only cap: Go returns 65,537 bytes instead. -/
public def scalarFloatTextFailures : List (String × String × Error × Option String) :=
  [("str_arity", setup ++ "out = str(note(1, 1.0), note(2, 2.0))\n",
      .builtinArity (.stringRender .str) 1 1 2, some "str: got 2 arguments, want exactly 1"),
   ("percent_late", setup ++ "out = note(1, '%s%s%q') % note(2, ('a'*65536, 1.0, 2.0))\n",
      .percentUnknown 113, some "unknown conversion %q"),
   ("format_late", setup ++ "out = note(1, '{}{!r}{missing}').format(*note(2, ['a'*65536, 1.0]))\n",
      .formatMissingKeyword "missing".toUTF8.data.toList, some "format: keyword missing not found"),
   ("percent_cap", setup ++ "out = note(1, '%s%r') % note(2, ('a'*65534, 1.0))\n",
      .sequenceSizeLimit 65537, none),
   ("format_cap", setup ++ "out = note(1, '{}{!r}').format(*note(2, ['a'*65534, 1.0]))\n",
      .sequenceSizeLimit 65537, none)]

private def checksEffects (value : Lists.Value) (heap : Heap) (frozen : Bool) (trace : List Int) : Bool :=
  match value with
  | .list address =>
    match heap[address]? with
    | some ⟨.list actual, isFrozen⟩ => isFrozen == frozen && actual == trace.map (fun n => .scalar (.int n))
    | _ => false
  | _ => false

private def checkFault (source : String) (expected : Error) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok events := frame.bindingValue (globalSlot "events") | return false
  return reached.iterators == caller.iterators && checksEffects events frame.heap false [1, 2] &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && error == expected

#guard scalarFloatTextFailures.all fun (_, source, expected, _) => checkFault source expected

#guard match runUtf8 scalarFloatTextSuccess.toUTF8 with
  | .ok (.ok published state) =>
    let cap := (String.ofList (List.replicate 65533 'a') ++ "1.0").toUTF8.data
    let expected := ["-0.0".toUTF8.data, "100000.0".toUTF8.data, "1e-05|1e+06".toUTF8.data,
      "1.0".toUTF8.data ++ #[195], cap, cap, "9007199254740993|9007199254740993|9.007199254740992e+15".toUTF8.data]
    (published.exports.lookup "events").any (fun v => checksEffects v state.heap true [1, 2, 3, 4]) &&
      state.iterators.isEmpty && (scalarFloatTextSuccessGlobals.zip expected).all (fun (name, bytes) =>
        (published.exports.lookup name |>.bind Value.stringBytes?) == some bytes)
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module
