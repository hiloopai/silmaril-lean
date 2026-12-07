module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordOnlyChecks
import all Silmaril.Languages.Starlark.Frontend.Module.Loader.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Frontend.Defs
import all Silmaril.Languages.Starlark.Frontend.Lexer.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.Loader

public def defaultProducerLabel := "pkg:defaults"
public def defaultWrapperLabel := "pkg:relay"

public def defaultProducer :=
  "# 雪\ndef make(tag):\n  return [tag]\ndef _need(required):\n  return required\n" ++
  "def fail(tag):\n  effect=[tag]\n  return _need()"

/-- The Go-only trace has the same return and failure paths with print probes. -/
public def tracedDefaultProducer :=
  defaultProducer.replace "  return [tag]" "  print(tag)\n  return [tag]" |>.replace
    "  effect=[tag]" "  print(tag)\n  effect=[tag]"

public def defaultWrapper :=
  "# 鍵\nload('pkg:defaults', make='make')\n" ++
  "def relay(select=False, first=make(11), *, second=make(22)):\n" ++
  "  return second if select else first"

public def comprehensionDefaultWrapper :=
  defaultWrapper.replace "first=make(11)" "first=[item[0] for item in [make(11)]]"

public def failingDefaultWrapper :=
  "# 鍵\nload('pkg:defaults', make='make', fail='fail')\n" ++
  "def relay(first=make(11), middle=fail(22), *, last=make(33)):\n  return first\nmarker=99"

private def consumerPrefix := "# 橋\nload('pkg:relay', imported='relay')\n"

public def defaultConsumer :=
  consumerPrefix ++
  "out=(imported(), imported(), imported(True), imported(True), imported(first=[99]), imported(True, second=[88]))"

public def failingDefaultConsumer := consumerPrefix ++ "out=imported(first=[99])"

private def graph (wrapper consumer : String) : Array TextEntry :=
  #[⟨defaultProducer.toUTF8, []⟩,
    ⟨wrapper.toUTF8, [(defaultProducerLabel, 0)]⟩,
    ⟨consumer.toUTF8, [(defaultWrapperLabel, 1)]⟩]

private def listTags (state : Lists.State) : List Int :=
  state.heap.toList.filterMap fun cell =>
    match cell.contents with | .list [.scalar (.int tag)] => some tag | _ => none

private def success : Bool := Id.run do
  let .ok (.ok published session) := loadUtf8 (graph defaultWrapper defaultConsumer) 2 | return false
  let state := session.runtime
  let some wrapper := session.cache.lookup 1 | return false
  let some (.function closureAddress) := wrapper.exports.lookup "relay" | return false
  let some ⟨.function closure, true⟩ := state.heap[closureAddress]? | return false
  let some (.tuple resultAddress) := published.exports.lookup "out" | return false
  let some ⟨.tuple [.list a, .list again, .list b, .list next, .list overrideA, .list overrideB] _, true⟩ :=
    state.heap[resultAddress]? | return false
  return session.cache.map Prod.fst == [2, 1, 0] && closure.declaration == 3 &&
    closure.defaults.map (fun (slot, value) => (slot.name, value)) ==
      [("select", .scalar (.bool false)), ("first", .list a), ("second", .list b)] &&
    a == again && b == next && listTags state == [11, 22, 99, 88] &&
    state.heap[a]? == some ⟨.list [.scalar (.int 11)], true⟩ &&
    state.heap[b]? == some ⟨.list [.scalar (.int 22)], true⟩ &&
    state.heap[overrideA]? == some ⟨.list [.scalar (.int 99)], true⟩ &&
    state.heap[overrideB]? == some ⟨.list [.scalar (.int 88)], true⟩

#guard success

-- The staged header reads the file-local import and publishes a frozen
-- default whose original address is returned on both omitted calls.
#guard (Id.run do
  let .ok (.ok published session) := loadUtf8 (graph comprehensionDefaultWrapper defaultConsumer) 2 |
    return false
  let state := session.runtime
  let some wrapper := session.cache.lookup 1 | return false
  let some (.function fn) := wrapper.exports.lookup "relay" | return false
  let .ok closure _ := Functions.getClosure fn state | return false
  let [(_, _), (first, .list saved), (_, .list second)] := closure.defaults | return false
  let some (.tuple result) := published.exports.lookup "out" | return false
  let some ⟨.tuple [.list a, .list b, .list c, .list d, .list _, .list _] _, true⟩ := state.heap[result]? |
    return false
  return first == Modules.fileSlot "first" && a == saved && b == saved && c == second && d == second &&
    state.heap[saved]? == some ⟨.list [.scalar (.int 11)], true⟩ &&
    state.heap[second]? == some ⟨.list [.scalar (.int 22)], true⟩ : Bool)

private def failure : Bool := Id.run do
  let .ok (.error (.initialization 1 (.runtime (.namedMissingArguments _ ["required"]))) session) :=
    loadUtf8 (graph failingDefaultWrapper failingDefaultConsumer) 2 | return false
  let state := session.runtime
  return session.cache.map Prod.fst == [0] && listTags state == [11, 22] &&
    !state.heap.any (fun cell =>
      match cell.contents with
      | .function closure => closure.declaration == 3
      | .binding (some (.scalar (.int 99))) => true
      | _ => false)

#guard failure

private def resolvedDefaults : Bool := Id.run do
  let .ok prepared := prepare (graph defaultWrapper defaultConsumer) | return false
  let some wrapper := prepared.manifest[1]? | return false
  let [.load .., .exec (.define "relay" 3)] := wrapper.source.commands | return false
  let some declaration := prepared.program[3]? | return false
  match declaration.signature.defaulted with
  | [(⟨.local, "select"⟩, .atom (.read (.predeclared (.bool false)))),
     (⟨.local, "first"⟩, .call (.atom (.read (.bound ⟨.local, "make"⟩))) [.atom (.scalar (.int 11))] [] none none),
     (⟨.local, "second"⟩, .call (.atom (.read (.bound ⟨.local, "make"⟩))) [.atom (.scalar (.int 22))] [] none none)] =>
    return true
  | _ => return false

#guard resolvedDefaults

public def defaultHeaderSource :=
  "# 鍵\r\nload('pkg:defaults', make='make')\r\ndef relay(first=make(1),\r\n" ++
  "  *, second=make(2),):\r\n  return len(first)"

public def defaultFormalSpans : List Span := [
  ⟨⟨52, 3, 11⟩, ⟨65, 3, 24⟩⟩, ⟨⟨70, 4, 3⟩, ⟨71, 4, 4⟩⟩, ⟨⟨73, 4, 6⟩, ⟨87, 4, 20⟩⟩]

private def observedSpans : Option (List Span × List Span × List (Span × Span × List Span)) := do
  let [_, command] ← (parseFileUtf8 defaultHeaderSource.toUTF8).toOption | none
  let .define fn := command.command | none
  let group ← fn.keywordOnly
  let [first] := fn.parameters | none
  let [second] := group.parameters | none
  let [_, lowered] ← (Frontend.Module.parseUtf8 defaultHeaderSource.toUTF8).toOption.map (·.commands) | none
  return ([first.span, group.separator, second.span],
    [first, second].filterMap (fun formal => formal.defaultValue.map CallOperand.span),
    lowered.applications.map fun app => (app.span, app.callee, app.operands.ordered))

example : observedSpans = some (defaultFormalSpans,
    [⟨⟨58, 3, 17⟩, ⟨65, 3, 24⟩⟩, ⟨⟨80, 4, 13⟩, ⟨87, 4, 20⟩⟩], [
    (⟨⟨58, 3, 17⟩, ⟨65, 3, 24⟩⟩, ⟨⟨58, 3, 17⟩, ⟨62, 3, 21⟩⟩, [⟨⟨63, 3, 22⟩, ⟨64, 3, 23⟩⟩]),
    (⟨⟨80, 4, 13⟩, ⟨87, 4, 20⟩⟩, ⟨⟨80, 4, 13⟩, ⟨84, 4, 17⟩⟩, [⟨⟨85, 4, 18⟩, ⟨86, 4, 19⟩⟩]),
    (⟨⟨101, 5, 10⟩, ⟨111, 5, 20⟩⟩, ⟨⟨101, 5, 10⟩, ⟨104, 5, 13⟩⟩, [⟨⟨105, 5, 14⟩, ⟨110, 5, 19⟩⟩])]) :=
  by decide +kernel

public def defaultCallHeaderControls : List HeaderControl := [
  ⟨"default-spread-outside-profile", "def f(x=g(*xs)):\n  pass", .unsupported .callArguments, true, none⟩,
  ⟨"default-computed-callee-outside-profile", "def f(x=g()()):\n  pass", .unsupported .call, true, none⟩,
  ⟨"default-conditional-call-outside-profile", "def f(x=0 if g() else 1):\n  pass", .unsupported .call, true, none⟩,
  ⟨"default-string-for-is-not-comprehension", "def f(x=g('for')):\n  pass", .unsupported .callArguments, true, none⟩,
  ⟨"default-call-malformed-arguments", "def f(x=g(1 2)):\n  pass", .expected "',' or ')'", false, none⟩]

#guard defaultCallHeaderControls.all fun control =>
  match parseFileUtf8 control.source.toUTF8 with
  | .error diagnostic => diagnostic.kind == control.diagnostic
  | .ok _ => false

end Silmaril.Languages.Starlark.Frontend.Module.Loader
