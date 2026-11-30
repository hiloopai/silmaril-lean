module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordOnlyChecks
public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Loader.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks

namespace Silmaril.Languages.Starlark.Frontend.Module.Loader

public def collectorProducerLabel := "pkg:pack"
public def collectorWrapperLabel := "pkg:relay"

public def collectorProducer :=
  "# 雪\ndef pack(base, collected, quota, ready):\n  if ready:\n    return collected\n" ++
  "  return (base, quota, collected)"

public def collectorWrapper :=
  "# 鍵\r\nload('pkg:pack', loaded='pack')\r\nseed=7\r\ndef relay(base=5,\r\n" ++
  "  * rest, quota=seed, ready,):\r\n  return loaded(base, rest, quota, ready)"

private def consumerPrefix := "# 橋\nload('pkg:relay', imported='relay')\n"

public inductive CollectorObservation where
  | packed (base quota : Int) (surplus : List Int)
  | alias
  | missingKeyword
  deriving DecidableEq

public structure CollectorControl where
  name : String
  source : String
  expected : CollectorObservation

/-- Both loaders run the same producer, exported wrapper and consumer text. -/
public def collectorControls : List CollectorControl := [
  ⟨"loaded-collector-empty-and-defaults", consumerPrefix ++ "out=imported(ready=False)", .packed 5 7 []⟩,
  ⟨"loaded-collector-surplus-and-override", consumerPrefix ++ "out=imported(1, 2, 3, ready=False, quota=8)",
    .packed 1 8 [2, 3]⟩,
  ⟨"loaded-collector-reference-identity",
    consumerPrefix ++ "_item=[31]\nout=imported(1, _item, 22, _item, ready=True)", .alias⟩,
  ⟨"loaded-collector-missing-required-keyword",
    consumerPrefix ++ "out=imported(1, 2, 3, quota=8)\nmarker=99", .missingKeyword⟩]

private def collectorGraph (source : String) : Array TextEntry :=
  #[⟨collectorProducer.toUTF8, []⟩,
    ⟨collectorWrapper.toUTF8, [(collectorProducerLabel, 0)]⟩,
    ⟨source.toUTF8, [(collectorWrapperLabel, 1)]⟩]

private def publishedTuple (state : Lists.State) (value : Lists.Value) : Option (List Lists.Value) := do
  let .tuple address := value | none
  let some ⟨.tuple values _, true⟩ := state.heap[address]? | none
  return values

private def observedTuple (state : Lists.State) (value : Lists.Value) : Option CollectorObservation := do
  let items ← publishedTuple state value
  match items with
  | [.scalar (.int base), .scalar (.int quota), packed] =>
    let surplus ← publishedTuple state packed
    let integers ← surplus.mapM fun item => match item with
      | .scalar (.int n) => some n
      | _ => none
    return .packed base quota integers
  | [.list left, .scalar (.int 22), .list right] =>
    let some ⟨.list [.scalar (.int 31)], true⟩ := state.heap[left]? | none
    if left == right && state.heap.any
        (fun cell => cell.contents == .binding (some (.list left))) then some .alias
    else none
  | _ => none

private def observeCollector (source : String) : Option CollectorObservation :=
  match loadUtf8 (collectorGraph source) 2 with
  | .ok (.ok published session) =>
    if session.cache.map Prod.fst == [2, 1, 0] then
      (published.exports.lookup "out").bind (observedTuple session.runtime)
    else none
  | .ok (.error (.initialization 2 (.runtime (.missingArguments ["ready"]))) session) =>
    if session.cache.map Prod.fst == [1, 0] && !session.runtime.heap.any (fun cell =>
        match cell.contents with
        | .tuple .. | .binding (some (.scalar (.int 99))) => true
        | _ => false) then some .missingKeyword
    else none
  | _ => none

#guard collectorControls.all fun control => decide (observeCollector control.source = some control.expected)

private def resolvedHeader : Bool := Id.run do
  let .ok prepared := prepare (collectorGraph consumerPrefix) | return false
  let some declaration := prepared.program[1]? | return false
  return declaration.signature.positional.map (·.slot.name) == ["base"] &&
    declaration.signature.keywordOnly.map (·.slot.name) == ["quota", "ready"] &&
    declaration.signature.varargs.map (·.name) == some "rest" &&
    declaration.signature.kwargs.isNone &&
    declaration.signature.slots.map (·.name) == ["base", "quota", "ready", "rest"] &&
    declaration.signature.defaulted.map (·.1.name) == ["base", "quota"]

#guard resolvedHeader

/-- Go reports the whole formal span for each header item. -/
public def collectorFormalSpans : List Span := [
  ⟨⟨58, 4, 11⟩, ⟨64, 4, 17⟩⟩, ⟨⟨69, 5, 3⟩, ⟨75, 5, 9⟩⟩,
  ⟨⟨77, 5, 11⟩, ⟨87, 5, 21⟩⟩, ⟨⟨89, 5, 23⟩, ⟨94, 5, 28⟩⟩]

private def headerSpans : Option (List Span × Span × Span) := do
  let [_, _, command] ← (parseFileUtf8 collectorWrapper.toUTF8).toOption | none
  let .define fn := command.command | none
  let group ← fn.keywordOnly
  let collector ← group.collector
  let parsed ← (Frontend.Module.parseUtf8 collectorWrapper.toUTF8).toOption
  let [_, _, lowered] := parsed.commands | none
  match collector.name, lowered.command with
  | "rest", .define "relay" ⟨[⟨"base", some (.plain (.scalar (.int 5)))⟩],
      [⟨"quota", some (.plain (.scalar (.read "seed")))⟩, ⟨"ready", none⟩], some "rest", none⟩ _ =>
    return (fn.parameters.map LocatedParameter.span ++ [collector.span] ++ group.parameters.map LocatedParameter.span,
      group.separator, collector.nameSpan)
  | _, _ => none

example : headerSpans = some
    (collectorFormalSpans, ⟨⟨69, 5, 3⟩, ⟨70, 5, 4⟩⟩, ⟨⟨71, 5, 5⟩, ⟨75, 5, 9⟩⟩) := by decide +kernel

public def collectorHeaderControls : List HeaderControl := [
  ⟨"collector-cannot-have-default", "def f(*rest=1):\n  pass", .expected "',' or ')'", false, none⟩,
  ⟨"collector-needs-comma", "def f(*rest ready):\n  pass", .expected "',' or ')'", false, none⟩,
  ⟨"collector-repeated-boundary", "def f(*args, *, x):\n  pass", .expected "a single '*' parameter boundary",
    true, some "multiple * parameters not allowed"⟩,
  ⟨"collector-duplicates-positional", "def f(rest, *rest):\n  pass", .duplicateParameter "rest",
    true, some "duplicate parameter: rest"⟩,
  ⟨"collector-duplicates-keyword-only", "def f(*rest, rest):\n  pass", .duplicateParameter "rest",
    true, some "duplicate parameter: rest"⟩,
  ⟨"collector-with-keyword-collector", "def f(*rest, **kw):\n  pass", .unsupported .parameters, true, none⟩,
  ⟨"collector-with-nested-call-default", "def f(*rest, x=g(h())):\n  pass", .unsupported .callArguments, true, none⟩]

private def diagnosticOf {α : Type} : Except Diagnostic α → Option Diagnostic
  | .error diagnostic => some diagnostic
  | .ok _ => none

#guard collectorHeaderControls.all fun control =>
  (diagnosticOf (parseFileUtf8 control.source.toUTF8)).map Diagnostic.kind == some control.diagnostic

public def collectorModuleControls : List Frontend.Module.Control := [
  ⟨"collector-without-keyword-suffix", "def f(*rest):\n  return len(rest)\nout=f(1, 2)", .exportedInt 2⟩,
  ⟨"collector-with-required-only-suffix",
    "def f(*rest, ready,):\n  return ready if rest else 0\nout=f(1, ready=7)", .exportedInt 7⟩,
  ⟨"collector-with-defaulted-only-suffix",
    "def f(*rest, quota=4):\n  return quota\nout=f()", .exportedInt 4⟩,
  ⟨"collector-preserves-positional-default-order-validation",
    "def f(a=1, b, *rest):\n  pass", .requiredAfterDefault "b"⟩]

#guard collectorModuleControls.all fun control => decide (Frontend.Module.observe control.source = some control.expected)

example : diagnosticOf (parseFunctionUtf8 "# 雪\r\ndef f(*rest):\r\n  return 1".toUTF8) =
    some ⟨.unsupported .parameters, ⟨⟨13, 2, 7⟩, ⟨14, 2, 8⟩⟩⟩ := by decide +kernel

end Silmaril.Languages.Starlark.Frontend.Module.Loader
