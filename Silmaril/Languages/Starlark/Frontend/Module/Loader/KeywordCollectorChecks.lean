module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordOnlyChecks
public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordOnlyChecks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks

namespace Silmaril.Languages.Starlark.Frontend.Module.Loader

open Modules (globalSlot)

public def kwargsProducerLabel := "pkg:collect"
public def kwargsWrapperLabel := "pkg:relay"

public def kwargsProducer :=
  "# 雪\ndef collect(base, ready, quota, rest, kw):\n  return (base, ready, quota, rest, kw)"

public def kwargsWrapper :=
  "# 鍵\r\nload('pkg:collect', loaded='collect')\r\ndef relay(base=5,\r\n" ++
  "  *rest, ready, quota=7, ** kw,):\r\n  return loaded(base, ready, quota, rest, kw)"

private def consumerPrefix := "# 橋\nload('pkg:relay', imported='relay')\n"

public inductive KwargsObservation where
  | empty (base quota : Int)
  | packed
  | overlap (key : String)
  | missing
  deriving DecidableEq

public structure KwargsControl where
  name : String
  source : String
  expected : KwargsObservation

public def kwargsControls : List KwargsControl := [
  ⟨"kwargs-empty-and-defaults", consumerPrefix ++ "out=imported(ready=False)", .empty 5 7⟩,
  ⟨"kwargs-named-slots-and-empty-collectors", consumerPrefix ++
    "out=imported(quota=20, ready=False, base=6)", .empty 6 20⟩,
  ⟨"kwargs-ordered-surplus-and-references", consumerPrefix ++
    "item=[31]\nout=imported(3, 8, item, z=item, ready=True, rest=item, kw=item, **{'a':9})", .packed⟩,
  ⟨"kwargs-overlap-with-formal", consumerPrefix ++
    "_reached=[44]\nout=imported(3, ready=True, **{'base':9})\nmarker=99", .overlap "base"⟩,
  ⟨"kwargs-overlap-with-surplus", consumerPrefix ++
    "_reached=[44]\nout=imported(extra=1, **{'extra':9})\nmarker=99", .overlap "extra"⟩,
  ⟨"kwargs-missing-required", consumerPrefix ++
    "_reached=[44]\nout=imported(3, 8, extra=9)\nmarker=99", .missing⟩]

private def graph (source : String) : Array TextEntry :=
  #[⟨kwargsProducer.toUTF8, []⟩, ⟨kwargsWrapper.toUTF8, [(kwargsProducerLabel, 0)]⟩,
    ⟨source.toUTF8, [(kwargsWrapperLabel, 1)]⟩]

private def int (n : Int) : Lists.Value := .scalar (.int n)

private def caller : Lists.State where
  heap := #[⟨.binding (some (.list 1)), false⟩, ⟨.list [int 63], false⟩]
  slots := fun name => if name = globalSlot "out" then some (.owned 0) else none
  bindings := fun name => if name = globalSlot "caller" then some (int 64) else none
  iterators := [1]

private def preservesCaller (state : Lists.State) : Bool :=
  state.heap.extract 0 caller.heap.size == caller.heap &&
  state.slots (globalSlot "out") == some (.owned 0) &&
  state.slots (globalSlot "marker") == none &&
  state.bindings (globalSlot "caller") == some (int 64) &&
  state.iterators == caller.iterators

private def entries (state : Lists.State) (address : Nat) :
    Option (List (Lists.Value × Lists.Value)) := do
  let some ⟨.dict items, true⟩ := state.heap[address]? | none
  return items.map fun item => (item.key, item.value)

private def observesExports (published : Modules.Published) (state : Lists.State)
    (expected : KwargsObservation) : Bool := Id.run do
  let some (.tuple result) := published.exports.lookup "out" | return false
  let some ⟨.tuple [base, ready, quota, .tuple positional, .dict keyword] _, true⟩ :=
    state.heap[result]? | return false
  let some ⟨.tuple rest _, true⟩ := state.heap[positional]? | return false
  match expected with
  | .empty expectedBase expectedQuota =>
    return published.exports.map Prod.fst == ["out"] && base == int expectedBase &&
      ready == .scalar (.bool false) && quota == int expectedQuota &&
      rest.isEmpty && entries state keyword == some []
  | .packed =>
    let some (.list original) := published.exports.lookup "item" | return false
    return published.exports.map Prod.fst == ["item", "out"] && base == int 3 &&
      ready == .scalar (.bool true) && quota == int 7 &&
      rest == [int 8, .list original] &&
      entries state keyword == some [(.string "z", .list original), (.string "rest", .list original),
        (.string "kw", .list original), (.string "a", int 9)] &&
      state.heap[original]? == some ⟨.list [int 31], true⟩
  | _ => return false

private def observesFailure (state : Lists.State) (expected : KwargsObservation)
    (error : Lists.Error) : Bool :=
  let tail := (state.heap.extract caller.heap.size state.heap.size).toList
  let data := tail.filter fun cell => match cell.contents with
    | .function _ | .binding _ => false
    | _ => true
  !tail.any (fun cell => cell.contents == .binding (some (int 99))) &&
  (match expected with
  | .overlap name =>
    error == .namedDuplicateArgument "relay" name &&
      data == [⟨.list [int 44], false⟩, ⟨.dict [⟨.string name, [.string name], int 9⟩], false⟩]
  | .missing => error == .namedMissingArguments "relay" ["ready"] && data == [⟨.list [int 44], false⟩]
  | _ => false)

private def sameCache (left right : Modules.Loader.Session) : Bool :=
  left.cache.map (fun (id, value) => (id, value.exports)) ==
    right.cache.map (fun (id, value) => (id, value.exports))

private def checks (prepared : Prepared) (expected : KwargsObservation)
    (start : Modules.Loader.Session) : Bool :=
  let preservesPrefix := fun (session : Modules.Loader.Session) =>
    session.runtime.heap.extract 0 start.runtime.heap.size == start.runtime.heap
  let reusesCache := fun (session : Modules.Loader.Session) =>
    start.cache.all fun (id, cached) =>
      (session.cache.lookup id |>.map Modules.Published.exports) == some cached.exports
  match prepared.load 2 start with
  | .ok published session =>
    session.cache.map Prod.fst == [2, 1, 0] && preservesCaller session.runtime &&
    preservesPrefix session && reusesCache session && observesExports published session.runtime expected &&
    (match prepared.load 2 session with
    | .ok cached hit => cached.exports == published.exports && sameCache hit session &&
        hit.runtime.heap == session.runtime.heap && preservesCaller hit.runtime
    | .error .. => false)
  | .error (.initialization 2 (.runtime error)) session =>
    session.cache.map Prod.fst == [1, 0] && preservesCaller session.runtime &&
    preservesPrefix session && reusesCache session && observesFailure session.runtime expected error
  | .error .. => false

private def checkColdAndPreloaded (control : KwargsControl) : Bool := Id.run do
  let .ok prepared := prepare (graph control.source) | return false
  let start : Modules.Loader.Session := { runtime := caller }
  let .ok wrapper preloaded := prepared.load 1 start | return false
  let some (.function _) := wrapper.exports.lookup "relay" | return false
  return preloaded.cache.map Prod.fst == [1, 0] && preservesCaller preloaded.runtime &&
    checks prepared control.expected start && checks prepared control.expected preloaded

#guard kwargsControls.all checkColdAndPreloaded

public def kwargsFormalSpans : List Span := [
  ⟨⟨56, 3, 11⟩, ⟨62, 3, 17⟩⟩, ⟨⟨67, 4, 3⟩, ⟨72, 4, 8⟩⟩,
  ⟨⟨74, 4, 10⟩, ⟨79, 4, 15⟩⟩, ⟨⟨81, 4, 17⟩, ⟨88, 4, 24⟩⟩,
  ⟨⟨90, 4, 26⟩, ⟨95, 4, 31⟩⟩]

private def headerSpans : Option (String × List Span × Span × Span) := do
  let [_, command] ← (parseFileUtf8 kwargsWrapper.toUTF8).toOption | none
  let .define fn := command.command | none
  let group ← fn.keywordOnly
  let rest ← group.collector
  let kwargs ← fn.kwargs
  return (kwargs.name, fn.parameters.map LocatedParameter.span ++ [rest.span] ++
    group.parameters.map LocatedParameter.span ++ [kwargs.span], kwargs.separator, kwargs.nameSpan)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
example : headerSpans = some
    ("kw", kwargsFormalSpans, ⟨⟨90, 4, 26⟩, ⟨92, 4, 28⟩⟩, ⟨⟨93, 4, 29⟩, ⟨95, 4, 31⟩⟩) := by decide +kernel

private def resolvedHeader : Option Bool := do
  let prepared ← (prepare (graph consumerPrefix)).toOption
  let declaration ← prepared.program[1]?
  return declaration.signature.slots.map (·.name) == ["base", "ready", "quota", "rest", "kw"] &&
    declaration.signature.positional.map (·.slot.name) == ["base"] &&
    declaration.signature.keywordOnly.map (·.slot.name) == ["ready", "quota"] &&
    declaration.signature.varargs.map (·.name) == some "rest" &&
    declaration.signature.kwargs.map (·.name) == some "kw" &&
    declaration.signature.defaulted.map (·.1.name) == ["base", "quota"]

#guard resolvedHeader == some true

public def kwargsHeaderControls : List HeaderControl := [
  ⟨"kwargs-requires-name", "def f(**):\n  pass", .expected "a name", false, none⟩,
  ⟨"kwargs-cannot-have-default", "def f(**kw=1):\n  pass", .expected "',' or ')'", false, none⟩,
  ⟨"kwargs-needs-comma", "def f(**kw next):\n  pass", .expected "',' or ')'", false, none⟩,
  ⟨"required-after-kwargs", "def f(**kw, next):\n  pass", .expected "')' after keyword collector",
    true, some "required parameter may not follow **kw"⟩,
  ⟨"default-after-kwargs", "def f(**kw, next=1):\n  pass", .expected "')' after keyword collector",
    true, some "optional parameter may not follow **kw"⟩,
  ⟨"star-after-kwargs", "def f(**kw, *rest):\n  pass", .expected "')' after keyword collector",
    true, some "* parameter may not follow **kw"⟩,
  ⟨"second-kwargs", "def f(**kw, **extra):\n  pass", .expected "')' after keyword collector",
    true, some "multiple ** parameters not allowed"⟩,
  ⟨"kwargs-duplicates-positional", "def f(kw, **kw):\n  pass", .duplicateParameter "kw",
    true, some "duplicate parameter: kw"⟩,
  ⟨"kwargs-duplicates-star", "def f(*kw, **kw):\n  pass", .duplicateParameter "kw",
    true, some "duplicate parameter: kw"⟩,
  ⟨"kwargs-duplicates-keyword-only", "# 雪\r\ndef f(*, kw, **kw):\r\n  pass", .duplicateParameter "kw",
    true, some "duplicate parameter: kw"⟩,
  ⟨"kwargs-does-not-fill-bare-star", "def f(*, **kw):\n  pass", .expected "a keyword-only parameter after '*'",
    true, some "bare * must be followed by keyword-only parameters"⟩]

private def diagnosticOf {α : Type} : Except Diagnostic α → Option Diagnostic
  | .error diagnostic => some diagnostic
  | .ok _ => none

#guard kwargsHeaderControls.all fun control =>
  (diagnosticOf (parseFileUtf8 control.source.toUTF8)).map Diagnostic.kind == some control.diagnostic

example : diagnosticOf (parseFileUtf8 "# 雪\r\ndef f(*, kw, **kw):\r\n  pass".toUTF8) =
    some ⟨.duplicateParameter "kw", ⟨⟨22, 2, 16⟩, ⟨24, 2, 18⟩⟩⟩ := by decide +kernel

public def kwargsModuleControls : List Frontend.Module.Control := [
  ⟨"kwargs-alone", "def f(**kw):\n  return len(kw)\nout=f(z=1)", .exportedInt 1⟩,
  ⟨"kwargs-with-positional-collector", "def f(*rest, **kw):\n  return len(kw)\nout=f(3, z=1)", .exportedInt 1⟩,
  ⟨"kwargs-with-required-only-bare-star", "def f(*, ready, **kw,):\n  return ready\nout=f(ready=6, z=1)", .exportedInt 6⟩,
  ⟨"kwargs-with-defaulted-bare-star", "def f(*, quota=4, **kw):\n  return quota\nout=f(z=1)", .exportedInt 4⟩,
  ⟨"kwargs-duplicate-explicit-actual", "def f(**kw):\n  return kw\nout=f(z=1, z=2)", .duplicateExplicitKeyword "z"⟩]

#guard kwargsModuleControls.all fun control => decide (Frontend.Module.observe control.source = some control.expected)

example : diagnosticOf (parseFunctionUtf8 "# 雪\r\ndef f(**kw):\r\n  return 1".toUTF8) =
    some ⟨.unsupported .parameters, ⟨⟨13, 2, 7⟩, ⟨15, 2, 9⟩⟩⟩ := by decide +kernel

end Silmaril.Languages.Starlark.Frontend.Module.Loader
