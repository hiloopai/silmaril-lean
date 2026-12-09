module

import Silmaril.Languages.Starlark.Frontend.Module.ListDefaults.Thms
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.ListDefaultChecks

open Lists Functions Modules

private def profile : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def spanned := "#雪\r\ndef f(x = [b\"\\xff\", \"é\\x00\"], *, y = []):\r\n\treturn x\r\n"

#guard match parseFileUtf8WithListDefaults profile spanned.toUTF8 with
  | .ok [⟨_, .define fn⟩] =>
    match fn.parameters, fn.keywordOnly.map LocatedKeywordOnly.parameters with
    | [⟨_, "x", some (.list sp [.bytes _ octets, .string _ text]), _⟩], some [⟨_, "y", some (.list empty []), _⟩] =>
      sp.start.line == 2 && sp.start.column == 11 && empty.start.line == 2 &&
      spanned.toUTF8.data.extract sp.start.byte sp.stop.byte == "[b\"\\xff\", \"é\\x00\"]".toUTF8.data &&
      spanned.toUTF8.data.extract empty.start.byte empty.stop.byte == "[]".toUTF8.data &&
      octets == #[255] && text.toUTF8.data == #[195,169,0]
    | _, _ => false
  | _ => false

private def run (source : String) :=
  (parseUtf8WithListDefaults profile source.toUTF8).map (fun parsed => parsed.run)

private def aliases := r#"events = []
def mark(n): events.append(n); return n
def f(x=[mark(1), mark(2)], *, y=[]): return x
a = f()
a.append(3)
b = f()
c = f([9])
"#

-- The omitted argument is the one saved object, not a new list on each call.
#guard match run aliases with
  | .ok (.ok (.ok p s)) => Id.run do
    let some (.function addr) := p.exports.lookup "f" | return false
    let .ok closure _ := getClosure addr s | return false
    let some (.list a) := p.exports.lookup "a" | return false
    let some (.list c) := p.exports.lookup "c" | return false
    let some (.list events) := p.exports.lookup "events" | return false
    return p.exports.lookup "b" == some (.list a) && a != c &&
      closure.defaults.lookup (fileSlot "x") == some (.list a) &&
      s.heap[a]? == some ⟨.list ([1,2,3].map fun n => .scalar (.int n)), true⟩ &&
      s.heap[events]? == some ⟨.list ([1,2].map fun n => .scalar (.int n)), true⟩
  | _ => false

private def staged := r#"events = []
def mark(n): events.append(n); return n
def f(x=[mark(1), [mark(n) for n in [2, 3]], mark(4)]): return x
out = f()
"#

#guard match run staged with
  | .ok (.ok (.ok p s)) => Id.run do
    let some (.list events) := p.exports.lookup "events" | return false
    let some (.list out) := p.exports.lookup "out" | return false
    let .ok [.scalar (.int 1), .list embedded, .scalar (.int 4)] _ := listElements out s | return false
    return s.heap[events]? == some ⟨.list ([1,2,3,4].map fun n => .scalar (.int n)), true⟩ &&
      s.heap[embedded]? == some ⟨.list ([2,3].map fun n => .scalar (.int n)), true⟩
  | _ => false

private def fails := r#"events = []
def mark(n): events.append(n); return n
def stop(n): events.append(n); fail("default")
def f(a=[mark(1)], b=[[stop(n) for n in [2, 3]], mark(4)], c=[mark(5)]): return a
"#

-- The first error in a staged list default preserves both already-reached
-- effects, but does not bind the definition or evaluate subsequent elements.
#guard Id.run do
  let .ok parsed := parseUtf8WithListDefaults profile fails.toUTF8 | return false
  let .ok linked := Resolve.resolve parsed.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let saved := Lists.Value.scalar (.int 41)
  let initial := ({iterators := [90,90], reports := some #[#[0]]} : State).write scratch saved
  let .error (.runtime (.explicitFail bytes)) reached := initializeModule linked.program (fun _ => none) linked.source initial |
    return false
  let restored := {reached with slots := (enter linked.source initial).slots}
  let .ok (.list events) := restored.bindingValue (globalSlot "events") | return false
  return restored.heap[events]? == some ⟨.list [.scalar (.int 1), .scalar (.int 2)], false⟩ &&
    (restored.bindingValue (globalSlot "f")).toOption.isNone &&
    bytes == "fail: default".toUTF8.data && reached.iterators == [90,90] &&
    reached.reports == initial.reports && (reached.bindingValue scratch).toOption == some saved

-- This entry point does not admit a postfix, operator, or other constructor
-- outside an otherwise whole display just because it starts with '['.
#guard (parseFileUtf8WithListDefaults profile "def f(x=[1][0]): pass\n".toUTF8).isOk == false
#guard (parseFileUtf8WithListDefaults profile "def f(x=[1]+[2]): pass\n".toUTF8).isOk == false
#guard (parseFileUtf8WithQuotedDefaults profile aliases.toUTF8).isOk == false

end Silmaril.Languages.Starlark.Frontend.Module.ListDefaultChecks
