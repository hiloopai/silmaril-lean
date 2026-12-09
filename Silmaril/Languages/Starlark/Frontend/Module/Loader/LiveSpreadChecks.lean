module

meta import Lean.Elab.Tactic.Cbv

import Silmaril.Languages.Starlark.Frontend.Module.Loader.Thms
import Silmaril.Languages.Starlark.Modules.Resolve.Capture.Trace.Published.Imports.Thms
import Silmaril.Languages.Starlark.Functions.Lowering.Quote.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Defs
import all Silmaril.Languages.Starlark.Frontend.Lexer.Defs
import all Silmaril.Languages.Starlark.Modules.Resolve.Defs
import all Silmaril.Languages.Starlark.Functions.Lowering.Resolve.Defs
meta import Silmaril.Languages.Starlark.Modules.Resolve.Defs
meta import Silmaril.Languages.Starlark.Modules.Defs
meta import Silmaril.Languages.Starlark.Frontend.Defs
meta import Silmaril.Languages.Starlark.Modules.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.Loader

open Modules (fileSlot globalSlot)
open Modules.Resolve (ResolvedModule resolve)
open Modules.Resolve.Capture
open Modules.Resolve.Capture.Trace.Published
open Modules.Resolve.Capture.Trace.Published.Imports
open Modules.Resolve.Capture.Trace.Defaults
open Modules.Resolve.Capture.Trace.Defaults.Nested.Sequence (PreservesDeclarations)
open Modules.Resolve.Capture.Trace.Defaults.Nested.Sequence.Recursive (Site)
open scoped Functions.Lowering.Quote

public def spreadProducerLabel := "pkg:take"
public def spreadWrapperLabel := "pkg:relay"

public def spreadProducer := "# 雪\ndef take(first, tag, other):\n  return first\n"

private def wrapperPrefix := "# 鍵\r\nload('pkg:take', loaded='take')\r\n"
private def consumerPrefix := "# 橋\nload('pkg:relay', bound='relay')\nitem=[88]\n"

public inductive LiveSpreadObservation where
  | shared | overlap | mappingFirst | starOperand | mappingOperand
  deriving DecidableEq

public structure LiveSpreadControl where
  name : String
  wrapper : String
  source : String
  expected : LiveSpreadObservation

private def forwardingText (overlap : Bool) : String :=
  wrapperPrefix ++ "def relay(*rest, **kw):\r\n  return loaded(" ++
    (if overlap then "other=[71], " else "") ++ "*rest, **kw)\r\n"

private def forwardingConsumer (overlap : Bool) : String :=
  consumerPrefix ++ "out=bound(item, 7, other=item)\n" ++ (if overlap then "marker=99\n" else "")

private def reachedWrapper := wrapperPrefix ++
  "def relay(xs, kw):\r\n  return loaded(other=[71], *xs, **kw)\r\n"

public def liveSpreadControls : List LiveSpreadControl := [
  ⟨"live-spreads-shared", forwardingText false, forwardingConsumer false, .shared⟩,
  ⟨"live-spreads-overlap", forwardingText true, forwardingConsumer true, .overlap⟩,
  ⟨"live-spreads-mapping-first", reachedWrapper,
    consumerPrefix ++ "out=bound(17, 18)\nmarker=99\n", .mappingFirst⟩,
  ⟨"live-spreads-star-operand-first", reachedWrapper,
    consumerPrefix ++ "out=bound(other=[72], *xs, **kw)\nxs=17\nkw=18\nmarker=99\n", .starOperand⟩,
  ⟨"live-spreads-operand-before-expansion", reachedWrapper,
    consumerPrefix ++ "xs=17\nout=bound(other=[72], *xs, **kw)\nkw=18\nmarker=99\n", .mappingOperand⟩]

private def textGraph (wrapper consumer : String) : Array TextEntry :=
  #[⟨spreadProducer.toUTF8, []⟩, ⟨wrapper.toUTF8, [(spreadProducerLabel, 0)]⟩,
    ⟨consumer.toUTF8, [(spreadWrapperLabel, 1)]⟩]

private def int (n : Int) : Lists.Value := .scalar (.int n)
private def intCode (n : Int) : Functions.Lowering.Expr := .atom (.scalar (.int n))
private def localRead (name : String) := Leaf.readOperand (fileSlot name)
private def globalRead (name : String) := Leaf.readOperand (globalSlot name)

private def producerGlobals : List String := ["take"]

private def takeSite : Site (moduleLex producerGlobals) [] none none .global where
  name := "take"
  target := by decide
  parameters := ⟨["first", "tag", "other"], []⟩
  source := .ret (some starlark%[first])
  binders := []
  locals := []
  collects := .ret _
  localOrder := .nil
  body := ⟨.returnExpr (localRead "first"), [fileSlot "first"]⟩
  free := []
  selects := .owned (.owned (by decide)) .nil
  defaults := []
  lexical := .nil

private def takeRoot : Root producerGlobals where
  keywords := []
  varargs := none
  kwargs := none
  site := takeSite
  lexical := .nil
  seed := #[]
  bodyTable := #[]
  children := []
  suite := .plain (.straight (source := .ret starlark%[first])
    (.ret (.read (by decide) (.owned (by decide)) (.owned (by decide)))))

private def producerExports : Environment := update (fun _ => none) "take" (some takeRoot.callable)

private theorem producerPlan : Plan (Modules.Resolve.Capture.Trace.names [takeRoot.command])
    (fun _ => none) [takeRoot.command] #[] [.exec (.define "take" 0)] takeRoot.table producerExports :=
  .define takeRoot .done

private def producerLoad : ImportSite :=
  .single spreadProducerLabel "take" "loaded" (by simp [Modules.isPublic, String.startsWith_string_eq_false_iff])

private def wrapperLoad : ImportSite :=
  .single spreadWrapperLabel "relay" "bound" (by simp [Modules.isPublic, String.startsWith_string_eq_false_iff])

private abbrev RelayBlock :=
  wrapperBlock ⟨[], []⟩ [] (some "rest") (some "kw") producerLoad.aliases ["relay"]

open Nested.Sequence.Recursive.Call.Named (Operands)

private def relayKeywords : Bool → Operands RelayBlock
  | false => .empty
  | true => ⟨[("other", starlark%[[71]])], [("other", .list [intCode 71])], [],
      .cons (.list (.int 71)) .nil, by decide⟩

private def relay (overlap : Bool) : WrapperDeclaration "loaded" producerLoad.aliases ["relay"] where
  name := "relay"
  target := by decide
  visible := by decide
  legalAlias := by decide
  parameters := ⟨[], []⟩
  keywordOnly := []
  varargs := some "rest"
  kwargs := some "kw"
  unshadowed := by decide
  arguments := []
  codes := []
  reads := []
  operands := .nil
  keywords := relayKeywords overlap
  star := some (.operand (source := starlark%[rest])
    (.read (by decide) (.owned (by decide)) (.owned (by decide))))
  mapping := some (.operand (source := starlark%[kw])
    (.read (by decide) (.owned (by decide)) (.owned (by decide))))
  selects := by
    cases overlap <;> exact .enclosing (.enclosing (by decide) (by decide))
      (.owned (.owned (by decide)) (.owned (.owned (by decide)) .nil))

private def middlePlan (overlap : Bool) : OrderedConsumer where
  imports := [producerLoad]
  globals := ["relay"]
  body := [.define (relay overlap)]
  declared := rfl

private def topGlobals (overlap : Bool) : List String :=
  ["item", "out"] ++ if overlap then ["marker"] else []

private theorem itemRead (overlap : Bool) :
    Body.Operand (block wrapperLoad.aliases (topGlobals overlap)) starlark%[item]
      (globalRead "item") [globalSlot "item"] := by
  cases overlap <;>
    exact .read (by decide) (.global (by decide) (by decide) (by decide)) (.module (by decide) (by decide) (by decide))

private def topCall (overlap : Bool) : Imports.Invocation wrapperLoad.aliases (topGlobals overlap) where
  callee := "bound"
  declared := .inl (by decide)
  legal := by decide
  destination := "out"
  destinationGlobal := by cases overlap <;> decide
  arguments := [starlark%[item], starlark%[7]]
  codes := [globalRead "item", intCode 7]
  reads := [globalSlot "item"]
  operands := .cons (itemRead overlap) (.cons (.int 7) .nil)
  keywords := ⟨[("other", starlark%[item])], [("other", globalRead "item")], [globalSlot "item"],
    .cons (itemRead overlap) .nil, by decide⟩

private def topPlan (overlap : Bool) : OrderedConsumer where
  imports := [wrapperLoad]
  globals := topGlobals overlap
  body := .assign "item" (by cases overlap <;> decide) (.list (.int 88)) .forget ::
    .invoke (topCall overlap) ::
    (if reached : overlap = true then
      [Step.assign "marker" (by rw [reached]; decide) (.int 99) .forget] else [])
  declared := by cases overlap <;> rfl

private def manifest (producer middle consumer : ResolvedModule) : Modules.Loader.Manifest :=
  #[⟨producer.source, []⟩, ⟨middle.source, [(spreadProducerLabel, 0)]⟩,
    ⟨consumer.source, [(spreadWrapperLabel, 1)]⟩]

private def checkedGraph (overlap : Bool) {producer middle consumer : ResolvedModule}
    (base : resolve [takeRoot.command] #[] = .ok producer)
    (mid : resolve (middlePlan overlap).commands producer.program = .ok middle)
    (top : resolve (topPlan overlap).commands middle.program = .ok consumer) :
    Chain.Graph producer.program (manifest producer middle consumer) := by
  let loaded := Callee.regular takeRoot.callable
  let wrapper := Callee.wrapper (relay overlap) producer.program.size loaded
  let exports : Modules.Loader.ModuleId → Tracked
    | 0 => Chain.rootExports producerExports
    | 1 => initial "relay" wrapper
    | _ => fun _ => none
  have throughMiddle := ordered_preserves (middlePlan overlap) mid
  have throughTop := ordered_preserves (topPlan overlap) top
  have size : producer.program.size = 1 := by rw [(plan_code producerPlan base).2]; rfl
  refine ⟨(topPlan overlap).commands, middle.program, consumer, top,
    fun i decl found => throughTop _ _ (throughMiddle _ _ found), exports, ?_⟩
  intro id bound
  have casesId : id = 0 ∨ id = 1 ∨ id = 2 := by change id < 3 at bound; omega
  rcases casesId with rfl | rfl | rfl
  · exact .root producerPlan rfl base (fun _ _ found => found) rfl
  · refine .ordered (finalEnv := some (initial "loaded" loaded)) (middlePlan overlap) mid
      (fun _ _ found => found) throughTop rfl ?_ ?_
    · exact .load (dependency := 0) (by decide) rfl (.found loaded rfl (.done _))
        (fun _ absent => by cases absent; exact .done _) (by simp)
    · refine ⟨⟨loaded, rfl, ?_, trivial⟩, ?_⟩
      · change 0 < producer.program.size
        omega
      · funext name
        by_cases same : name = "relay" <;>
          simp [exports, wrapper, loaded, middlePlan, trackSuite, Step.advance,
            initial, track, relay, same]
        rfl
  · refine .ordered (finalEnv := some (initial "bound" wrapper)) (topPlan overlap) top throughMiddle
      (fun _ _ found => found) rfl ?_ ?_
    · exact .load (dependency := 1) (by decide) rfl (.found wrapper rfl (.done _))
        (fun _ absent => by cases absent; exact .done _) (by simp)
    · constructor
      · cases overlap <;> exact ⟨wrapper, rfl, trivial⟩
      · funext name
        by_cases same : name = "bound" <;> cases overlap <;>
          simp [exports, topPlan, topGlobals, topCall, trackSuite, Step.advance, Copy.track,
            initial, track, same, wrapper, loaded, Callee.returned, Root.callable, takeRoot]

attribute [local cbv_eval] Modules.Resolve.compileBody.eq_def
  Silmaril.Languages.Starlark.Frontend.Module.readExpr_eq
  Silmaril.Languages.Starlark.Frontend.Module.startsWith_eq_prefix

private def exampleParsed (text : String) : ParsedModule :=
  (parseUtf8 text.toUTF8).toOption.getD ⟨[]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem parsedCommands (overlap : Bool) :
    ∃ producer middle consumer,
      parseUtf8 spreadProducer.toUTF8 = .ok producer ∧ producer.toCommands = [takeRoot.command] ∧
      parseUtf8 (forwardingText overlap).toUTF8 = .ok middle ∧ middle.toCommands = (middlePlan overlap).commands ∧
      parseUtf8 (forwardingConsumer overlap).toUTF8 = .ok consumer ∧ consumer.toCommands = (topPlan overlap).commands := by
  refine ⟨exampleParsed spreadProducer, exampleParsed (forwardingText overlap),
    exampleParsed (forwardingConsumer overlap), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals cases overlap <;> cbv

private def exampleResolved (commands : List Modules.Resolve.Command) (seed : Functions.Program) : ResolvedModule :=
  (resolve commands seed).toOption.getD ⟨#[], { globals := [], commands := [] }⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem resolvedCommands (overlap : Bool) :
    ∃ producer middle consumer,
      resolve [takeRoot.command] #[] = .ok producer ∧
      resolve (middlePlan overlap).commands producer.program = .ok middle ∧
      resolve (topPlan overlap).commands middle.program = .ok consumer := by
  refine ⟨exampleResolved [takeRoot.command] #[],
    exampleResolved (middlePlan overlap).commands (exampleResolved [takeRoot.command] #[]).program,
    exampleResolved (topPlan overlap).commands
      (exampleResolved (middlePlan overlap).commands (exampleResolved [takeRoot.command] #[]).program).program,
    ?_, ?_, ?_⟩
  · cbv
  all_goals cases overlap <;> cbv

private theorem checkedIntake (overlap : Bool) :
    ∃ (prepared : Prepared) (origin : Functions.Program) (graph : Chain.Graph origin prepared.manifest),
      prepare (textGraph (forwardingText overlap) (forwardingConsumer overlap)) = .ok prepared ∧
      graph.linked.program = prepared.program ∧ prepared.manifest.size = 3 := by
  obtain ⟨producerText, middleText, consumerText, parsedP, commandsP, parsedM, commandsM, parsedT, commandsT⟩ := parsedCommands overlap
  obtain ⟨producer, middle, consumer, base, mid, top⟩ := resolvedCommands overlap
  let prepared : Prepared := ⟨consumer.program, manifest producer middle consumer, #[producerText, middleText, consumerText], []⟩
  refine ⟨prepared, producer.program, checkedGraph overlap base mid top, ?_, rfl, rfl⟩
  simp only [String.toUTF8] at parsedP parsedM parsedT
  change parseUtf8With .legacy spreadProducer.toByteArray = _ at parsedP
  change parseUtf8With .legacy (forwardingText overlap).toByteArray = _ at parsedM
  change parseUtf8With .legacy (forwardingConsumer overlap).toByteArray = _ at parsedT
  simp [prepare, prepareWith, prepareUsing, prepared, textGraph, manifest, parsedP, parsedM, parsedT, commandsP,
    commandsM, commandsT, base, mid, top, Except.mapError, bind, Except.bind, pure, Except.pure]

example (overlap : Bool) (caller : Lists.State) (history : List Nat) (bounded : ∀ id ∈ history, id < 3) :
    ∃ (prepared : Prepared) (origin : Functions.Program) (graph : Chain.Graph origin prepared.manifest),
      prepare (textGraph (forwardingText overlap) (forwardingConsumer overlap)) = .ok prepared ∧
      ∃ entered out, Chain.Requests graph history ⟨caller, []⟩ entered ∧
        Chain.TraceRun prepared.manifest 2 entered out ∧
        Modules.Loader.Runs prepared.program prepared.manifest [] (.initialize 2) entered out ∧
        prepared.load 2 entered = out ∧
        Chain.Reached origin prepared.program prepared.manifest graph.exports 2 entered out := by
  obtain ⟨prepared, origin, graph, intake, linked, size⟩ := checkedIntake overlap
  exact ⟨prepared, origin, graph, intake, checked_requests prepared graph linked 2
    (by rw [size]; decide) caller history (by simpa only [size] using bounded)⟩

private def callerState : Lists.State where
  heap := #[⟨.binding (some (.list 1)), false⟩, ⟨.list [int 63], false⟩]
  slots := fun name => if name = globalSlot "out" then some (.owned 0) else none
  bindings := fun name => if name = globalSlot "caller" then some (int 64) else none
  iterators := [1]

private def retained (start reached : Modules.Loader.Session) : Bool :=
  reached.runtime.heap.extract 0 start.runtime.heap.size == start.runtime.heap &&
  reached.runtime.slots (globalSlot "out") == some (.owned 0) &&
  (reached.runtime.slots (fileSlot "bound")).isNone &&
  reached.runtime.bindings (globalSlot "caller") == some (int 64) &&
  reached.runtime.iterators == start.runtime.iterators &&
  start.cache.all (fun (id, published) =>
    (reached.cache.lookup id).map Modules.Published.exports == some published.exports)

private def collectorCells (item : Nat) : List Lists.Cell :=
  [⟨.tuple [.list item, int 7] none, false⟩,
    ⟨.dict [⟨.string "other", [.string "other"], .list item⟩], false⟩]

private def dataCells (state : Lists.State) : List Lists.Cell :=
  (state.heap.extract callerState.heap.size state.heap.size).toList.filter fun cell =>
    match cell.contents with | .binding _ | .function _ => false | _ => true

private def observes (prepared : Prepared) (expected : LiveSpreadObservation)
    (start : Modules.Loader.Session) : Bool := Id.run do
  match prepared.load 2 start with
  | .ok published final =>
    let some (.list item) := published.exports.lookup "item" | return false
    return expected == .shared && published.exports == [("item", .list item), ("out", .list item)] &&
      final.cache.map Prod.fst == [2, 1, 0] && retained start final &&
      dataCells final.runtime == ⟨.list [int 88], true⟩ :: collectorCells item
  | .error (.initialization 2 (.runtime error)) final =>
    let some consumer := prepared.manifest[2]? | return false
    let frame := Modules.enter consumer.source start.runtime
    let cell (name : String) := do
      let some (.owned address) := frame.slots (globalSlot name) | none
      final.runtime.heap[address]?
    let some ⟨.binding (some (.list item)), false⟩ := cell "item" | return false
    let residual := dataCells final.runtime
    return final.cache.map Prod.fst == [1, 0] && retained start final &&
      cell "out" == some ⟨.binding none, false⟩ && cell "marker" == some ⟨.binding none, false⟩ &&
      (match expected with
      | .overlap => error == .namedDuplicateArgument "take" "other" &&
          residual == ⟨.list [int 88], false⟩ :: collectorCells item ++ [⟨.list [int 71], false⟩]
      | .mappingFirst => error == .invalidStarStar &&
          residual == [⟨.list [int 88], false⟩, ⟨.list [int 71], false⟩]
      | .starOperand => error == .uninitialized (globalSlot "xs") &&
          residual == [⟨.list [int 88], false⟩, ⟨.list [int 72], false⟩] &&
          cell "xs" == some ⟨.binding none, false⟩ && cell "kw" == some ⟨.binding none, false⟩
      | .mappingOperand => error == .uninitialized (globalSlot "kw") &&
          residual == [⟨.list [int 88], false⟩, ⟨.list [int 72], false⟩] &&
          cell "kw" == some ⟨.binding none, false⟩
      | .shared => false)
  | .error .. => return false

private def coldAndPreloaded (control : LiveSpreadControl) : Bool := Id.run do
  let .ok prepared := prepare (textGraph control.wrapper control.source) | return false
  let cold : Modules.Loader.Session := ⟨callerState, []⟩
  let .ok wrapper ready := prepared.load 1 cold | return false
  let some (.function _) := wrapper.exports.lookup "relay" | return false
  return ready.cache.map Prod.fst == [1, 0] && retained cold ready &&
    observes prepared control.expected cold && observes prepared control.expected ready

#guard liveSpreadControls.all coldAndPreloaded

end Silmaril.Languages.Starlark.Frontend.Module.Loader
