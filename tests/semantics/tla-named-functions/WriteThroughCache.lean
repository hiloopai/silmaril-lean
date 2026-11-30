module

import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Assumptions.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Assumptions.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Thms
import Silmaril.Logic.Temporal.TLA.Resolution.Instances.Defs
meta import Silmaril.Logic.Temporal.TLA.Resolution.Instances.Defs
meta import Lean

open Silmaril.Logic.Temporal.TLA Resolution DataElab NamedFunctions.Source

private def fromResult {α ε : Type} [Repr ε] : Except ε α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError (reprStr error))

private def standardImports : ImportMap :=
  [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]

private def sourceId (name : String) : ModuleId := "tlaplus/" ++ Sequences.revision ++ "/" ++ name
private def root : ModuleId := sourceId "WriteThroughCache"
private def memoryImports : ImportMap := [("MemoryInterface", sourceId "MemoryInterface")]
private def instanceImports : ImportMap :=
  [("InternalMemory", sourceId "InternalMemory"), ("Memory", sourceId "Memory")]

private def checkProjection (unit : Surface.ModuleUnit) : IO Unit := do
  let root := "WriteThroughCache.vmem projection"
  let projected : Surface.Module := ⟨"WriteThroughCache", ["Naturals", "Sequences"],
    [.variables ["wmem", "memQ"], unit]⟩
  let checked ← fromResult (check projected root standardImports 32 (.ident "vmem"))
  let p := checked.predecessor
  let home : Site := ⟨root, [.unit 1, .body, .letDecl 0]⟩
  unless p.site == home && p.binder == .declared (home.child (.bound 0) |>.child (.binder 0)) &&
      p.base == .declared ⟨root, [.unit 0, .member 0]⟩ &&
      p.queue == .declared ⟨root, [.unit 0, .member 1]⟩ do
    throw (IO.userError s!"unexpected predecessor certificate: {reprStr p}")
  IO.println "WriteThroughCache.vmem projection: certified CHOOSE regression passed"

private def parse (dir : System.FilePath) (name : String) : IO Surface.Module := do
  let source ← fromResult (Surface.Parser.parseModule (← IO.FS.readFile (dir / (name ++ ".tla"))))
  unless source.name == name do throw (IO.userError s!"unexpected module header for {name}")
  return source

private def moduleAt (registry : CheckedRegistry) (id : ModuleId) : IO CheckedModule :=
  (registry.moduleAt id).getDM (throw (IO.userError s!"missing checked module {id}"))

private def requireReference (checked : CheckedModule) (path : Path) (id : BindingId) : IO Unit := do
  unless (checked.referenceAt path).map (·.target) == some id do
    throw (IO.userError s!"{checked.name} reference {reprStr path}: expected {reprStr id}")

private def expectResolutionError (result : Except Resolution.Diagnostic CheckedRegistry)
    (site : Site) (kind : Resolution.DiagnosticKind) : IO Unit := do
  let .error actual := result | throw (IO.userError s!"expected rejection at {reprStr site}")
  unless actual.site == site && actual.kind == kind do
    throw (IO.userError s!"expected {reprStr kind} at {reprStr site}, got {reprStr actual}")

private def qLenUnit : Site := ⟨root, [.unit 2]⟩
private def qLenId : BindingId := .declared ⟨root, [.unit 1, .member 0]⟩
private def natId : BindingId := .declared ⟨Sequences.naturalsId, [.member 0]⟩
private def gtId : BindingId := .declared ⟨Sequences.naturalsId, [.member 5]⟩

private def qLenTerm : Term Sequences.signature :=
  .logic .and
    (.mem false (.rigid qLenId) (.external natId 0 (show Sequences.signature natId = some 0 from rfl) []))
    (.external gtId 2 (show Sequences.signature gtId = some 2 from rfl) [.rigid qLenId, .numeral 0])

private def checkInterfaceOperators (registry : CheckedRegistry) (owner : ModuleId)
    (unit : Nat) : IO Unit := do
  let checked ← moduleAt registry owner
  let site : Site := ⟨owner, [.unit unit]⟩
  let some plan := checked.instanceAt site.path
    | throw (IO.userError s!"missing INSTANCE at {reprStr site}")
  unless plan.site == site && plan.target == sourceId "InternalMemory" do
    throw (IO.userError s!"unexpected INSTANCE edge at {reprStr site}")
  for (name, index) in [("Send", 0), ("Reply", 1)] do
    let id := BindingId.declared ⟨sourceId "MemoryInterface", [.unit 1, .member index]⟩
    unless (checked.bindingAt (.ident name)).any (fun b =>
        b.id == id && b.kind == .constant && b.slots == List.replicate 4 .expression) do
      throw (IO.userError s!"expected inherited operator {name} at {reprStr site}")
    let some (.operatorBinding origin captured) := plan.substitutions.lookup id
      | throw (IO.userError s!"missing implicit operator replacement for {name} at {reprStr site}")
    unless origin == site && captured == id do
      throw (IO.userError s!"unexpected implicit replacement for {name} at {reprStr site}")

open Data.Tagged in
private theorem holds_and_ofProp (B : Booleans Value.{0}) (p q : Prop) :
    B.holds (Logic.eval .and B (B.ofProp p) (B.ofProp q)) ↔ p ∧ q := by
  classical
  have different : B.trueValue ≠ B.falseValue := fun h => B.not_holds_false (h ▸ B.holds_true)
  by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.ofProp, Booleans.IsBoolean, hp, hq, different,
      B.holds_true, B.not_holds_false]

open Data.Tagged in
private theorem qlen_holds_iff (obligation : Assumptions.Obligation Sequences.signature)
    (shape : obligation.expression.term = qLenTerm) (policy : Tagged.Policy.{0})
    (invalid : SequencePolicy.{0}) (rigid : BindingId → Value.{0}) :
    obligation.holds policy.operations policy.booleans (Sequences.external policy invalid) rigid ↔
      ∃ n : Nat, 0 < n ∧ rigid qLenId = Value.integer n := by
  simp only [Assumptions.Obligation.holds, CheckedExpr.eval, shape, qLenTerm, Term.eval,
    Term.evalList, Bool.false_eq_true, ↓reduceIte, Operations.base]
  rw [Sequences.external_apply policy invalid (id := natId) (op := .inl .naturals)
      rfl (show Sequences.signature natId = some 0 from rfl) [],
    Sequences.external_apply policy invalid (id := gtId) (op := .inl .gt)
      rfl (show Sequences.signature gtId = some 2 from rfl) [rigid qLenId, policy.operations.numeral 0]]
  simp only [Sequences.numeric_apply, Tagged.Policy.gt_apply, Tagged.Policy.numeral_eq, Value.lt]
  let _ : Nonempty (BindingId → Value.{0}) := ⟨rigid⟩
  simp only [← policy.ofProp_eq, holds_and_ofProp, Tagged.Policy.mem_naturals, forall_const]
  constructor
  · rintro ⟨⟨n, hn⟩, hle, hne⟩
    refine ⟨n, ?_, hn.symm⟩
    by_contra h
    have hn0 : n = 0 := by omega
    exact hne (by simpa [hn0] using hn)
  · rintro ⟨n, hp, hn⟩
    refine ⟨⟨n, hn.symm⟩, ?_, ?_⟩
    · rw [hn, Value.le_integer, Value.isTrue_ofProp]
      change 0 ≤ (n : Int)
      omega
    · rw [hn, ne_eq, Value.integer_injective.eq_iff]
      change (0 : Int) ≠ n
      omega

private def checkQLen (graph : Registry) (rootInput interfaceInput : ModuleId × ModuleInput) :
    IO Unit := do
  let profile := Profile.namedFunctionInstanceSyntax
  let resolved ← fromResult (resolveAssumptionWith profile graph root 2)
  let checked ← moduleAt resolved root
  let body := qLenUnit.child .body
  let natPath := body.path ++ [.operand 0, .operand 1]
  let gtPath := body.path ++ [.operand 1]
  let qLenPaths := [body.path ++ [.operand 0, .operand 0], gtPath ++ [.operand 0]]
  requireReference checked natPath (.declared ⟨Sequences.naturalsId, [.unit 0]⟩)
  requireReference checked gtPath (.declared ⟨Sequences.naturalsId, [.unit 6]⟩)
  for path in qLenPaths do requireReference checked path qLenId
  unless checked.selectedUnit == some 2 && (checked.assumptionAt 2).isSome do
    throw (IO.userError "missing original anonymous QLen assumption")
  unless (checked.bindingAt (.ident "QLen")).map (·.id) == some qLenId &&
      checked.bindings.all (fun binding => binding.id != .declared qLenUnit) do
    throw (IO.userError "ASSUME must leave the original QLen binding and introduce no unit name")
  let parsedLevels ← fromResult (Levels.checkSelectedAssumption resolved)
  unless parsedLevels.expressionAt body == some (.fixed .constant) do
    throw (IO.userError "expected a constant-level assumption with parsed standard modules")

  let interpreted ← fromResult
    (resolveAssumptionWith profile ([rootInput, interfaceInput] ++ Sequences.inputs) root 2)
  let interpretedRoot ← moduleAt interpreted root
  requireReference interpretedRoot natPath natId
  requireReference interpretedRoot gtPath gtId
  for path in qLenPaths do requireReference interpretedRoot path qLenId
  let levels ← fromResult (Levels.checkSelectedAssumption interpreted Sequences.levels)
  unless levels.expressionAt body == some (.fixed .constant) &&
      !(Levels.check interpreted Sequences.levels).isOk &&
      !(Levels.checkSelectedOperator interpreted Sequences.levels).isOk do
    throw (IO.userError "expected a constant-level assumption with the original source site")
  let obligation ← fromResult (Assumptions.lower interpreted Sequences.levels Sequences.signature
    32 qLenUnit)
  let .logic .and (.mem false (.rigid left) (.external nat 0 _ []))
      (.external gt 2 _ [.rigid right, .numeral 0]) := obligation.expression.term
    | throw (IO.userError "unexpected QLen obligation syntax")
  unless obligation.site == qLenUnit && left == qLenId && right == qLenId && nat == natId &&
      gt == gtId do
    throw (IO.userError "unexpected QLen obligation identities")
  let .error (.expectedAssumption _) := Assumptions.lower interpreted Sequences.levels
      Sequences.signature 32 ⟨root, [.unit 12]⟩
    | throw (IO.userError "assumption lowering must reject an unselected unit")
  IO.println "WriteThroughCache.QLen: original unit 2 resolves and lowers to a constant-level model obligation"

private def checkIntact (dir : System.FilePath) (source : Surface.Module) (index : Nat) :
    IO Unit := do
  let naturals ← parse dir "Naturals"
  let sequences ← parse dir "Sequences"
  let interface ← parse dir "MemoryInterface"
  let internal ← parse dir "InternalMemory"
  let memory ← parse dir "Memory"
  let memoryInput := (sourceId "MemoryInterface", ModuleInput.parsed interface [])
  let imports := standardImports ++ memoryImports ++ instanceImports
  let rootInput := (root, ModuleInput.parsed source imports)
  let graph : Registry := [rootInput, memoryInput,
    (Sequences.naturalsId, .parsed naturals []),
    (Sequences.sequencesId, .parsed sequences [("Naturals", Sequences.naturalsId)]),
    (sourceId "InternalMemory", .parsed internal memoryImports),
    (sourceId "Memory", .parsed memory (memoryImports ++ instanceImports))]
  let profile := Profile.namedFunctionInstanceSyntax
  let registry ← fromResult (resolveOperatorWith profile graph root index)
  let checked ← moduleAt registry root
  let nat ← moduleAt registry Sequences.naturalsId
  let seq ← moduleAt registry Sequences.sequencesId
  let mem ← moduleAt registry (sourceId "MemoryInterface")
  unless checked.selectedUnit == some index &&
      checked.imports == [Sequences.naturalsId, Sequences.sequencesId, sourceId "MemoryInterface"] &&
      registry.modules.map Prod.fst == checked.imports ++ [root] &&
      (checked.bindingAt (.ident "vmem")).map (·.id) == some (.declared ⟨root, [.unit index]⟩) do
    throw (IO.userError "unexpected selected source scope or EXTENDS identities")
  for (id, _, operators) in Sequences.modules do
    let standard ← moduleAt registry id
    for (name, op) in operators do
      let some binding := standard.bindingAt name
        | throw (IO.userError s!"missing operator {reprStr name} in {standard.name}")
      unless binding.kind == .operator && binding.slots == List.replicate op.arity .expression &&
          !binding.isLocal && (checked.bindingAt name).map (·.id) == some binding.id do
        throw (IO.userError s!"wrong import origin or signature for {reprStr name}")
  let natural (unit : Nat) : BindingId := .declared ⟨Sequences.naturalsId, [.unit unit]⟩
  let seqLen : BindingId := .declared ⟨Sequences.sequencesId, [.unit 2]⟩
  let letPath : Path := [.unit index, .body, .letDecl 0]
  let domain := letPath ++ [.bound 0, .domain]
  requireReference checked domain (natural 11)
  requireReference checked (domain ++ [.operand 1]) seqLen
  requireReference checked (letPath ++ [.body, .operand 2, .operand 1, .operand 1]) (natural 2)
  requireReference checked (letPath ++ [.body, .operand 2, .operand 2, .operand 0, .operand 1])
    (natural 2)
  requireReference checked [.unit index, .body, .body, .operand 1] seqLen
  let some plan := seq.instanceAt [.unit 0]
    | throw (IO.userError "missing Sequences LOCAL INSTANCE Naturals")
  let range := Name.symbol .infix ".."
  unless plan.site == ⟨Sequences.sequencesId, [.unit 0]⟩ &&
      plan.target == Sequences.naturalsId && plan.parameters.isEmpty &&
      plan.substitutions.isEmpty && plan.members.isEmpty &&
      (seq.bindingAt range).any (fun b => b.id == natural 11 && b.isLocal) &&
      (nat.bindingAt range).any (fun b => b.id == natural 11 && !b.isLocal) do
    throw (IO.userError "Sequences must reuse the local Naturals identities")
  requireReference seq [.unit 2, .body, .domain] (natural 0)
  requireReference seq [.unit 2, .body, .body, .operand 1] (natural 11)
  for (name, path, kind, arity) in
      [("memInt", [.unit 0, .member 0], BindingKind.variable, 0),
       ("Send", [.unit 1, .member 0], .constant, 4), ("Reply", [.unit 1, .member 1], .constant, 4),
       ("InitMemInt", [.unit 1, .member 2], .constant, 0),
       ("Proc", [.unit 1, .member 3], .constant, 0), ("Adr", [.unit 1, .member 4], .constant, 0),
       ("Val", [.unit 1, .member 5], .constant, 0), ("MReq", [.unit 2], .operator, 0),
       ("NoVal", [.unit 3], .operator, 0)] do
    let id := BindingId.declared ⟨sourceId "MemoryInterface", path⟩
    unless (mem.bindingAt (.ident name)).any (fun b =>
        b.id == id && b.kind == kind && b.slots == List.replicate arity .expression) &&
        (checked.bindingAt (.ident name)).map (·.id) == some id do
      throw (IO.userError s!"wrong MemoryInterface origin for {name}")
  checkQLen graph rootInput memoryInput
  let intact ← fromResult (resolveWith profile graph root)
  checkInterfaceOperators intact root 3
  checkInterfaceOperators intact (sourceId "Memory") 0
  let memoryRegistry ← fromResult (resolveWith profile graph (sourceId "Memory"))
  let memoryLevels ← fromResult (Levels.check memoryRegistry)
  let memorySpec := BindingId.declared ⟨sourceId "Memory", [.unit 1]⟩
  unless (memoryLevels.operatorAt memorySpec).any (·.result.floor == .temporal) do
    throw (IO.userError "expected temporal Memory.Spec from intact instance replay")
  let intactLevels ← fromResult (Levels.check intact)
  let selectSite : Site := ⟨Sequences.sequencesId, [.unit 8]⟩
  let selectInput := BindingId.declared (selectSite.child (.parameter 0))
  let test := BindingId.declared (selectSite.child (.parameter 1))
  let some select := intactLevels.operatorAt (.declared selectSite)
    | throw (IO.userError "missing original SelectSeq summary")
  unless select.operatorParameters == [(test, 1)] &&
      select.result == ⟨.constant, [test, selectInput]⟩ &&
      select.maxArgumentLevels == [.action, .action] &&
      select.requirements.any (fun requirement =>
        requirement.condition == .operatorApplication test [.parameter selectInput]) do
    throw (IO.userError s!"unexpected level summary for SelectSeq: {reprStr select}")
  for (unit, level) in [(4, Levels.Level.state), (6, .state), (12, .state), (16, .action),
      (17, .temporal), (18, .temporal), (20, .temporal)] do
    unless intactLevels.expressionAt ⟨root, [.unit unit, .body]⟩ == some (.fixed level) do
      throw (IO.userError s!"unexpected intact WriteThroughCache level at unit {unit}")
  let some (.definition (.namedInstance .ordinary "M" [] ⟨"InternalMemory",
      [⟨.ident "mem", .expr (.ref (.operator (.ident "wmem")) [] [])⟩]⟩)) := source.units[3]?
    | throw (IO.userError "unexpected M INSTANCE edge")
  let some (.definition (.namedInstance .ordinary "LM" [] ⟨"Memory", []⟩)) := source.units[19]?
    | throw (IO.userError "unexpected LM INSTANCE edge")
  let .error ⟨site, .unknownName (.qualified ["M"] (.ident "IInit"))⟩ :=
      resolveOperatorWith profile graph root 4
    | throw (IO.userError "expected Init selection to reject the unchecked M!IInit reference")
  unless site.moduleId == root && site.path.take 2 == [.unit 4, .body] do
    throw (IO.userError s!"wrong Init reference location: {reprStr site}")
  IO.println "WriteThroughCache: intact imports and vmem reference origins checked"
  IO.println "WriteThroughCache.M and Memory.Inner capture inherited Send and Reply by identity"
  IO.println "Intact Memory and WriteThroughCache level-check with the original sources."

  -- Use the interpreted signatures for lowering. The parsed standard modules above
  -- establish declaration origin and arity. Their bodies provide no interpretation.
  let selected ← fromResult (checkSelected [rootInput, memoryInput] root index 32)
  let p := selected.predecessor
  let home : Site := ⟨root, letPath⟩
  unless p.site == home && p.binder == .declared (home.child (.bound 0) |>.child (.binder 0)) &&
      p.base == .declared ⟨root, [.unit 0, .member 0]⟩ &&
      p.queue == .declared ⟨root, [.unit 0, .member 4]⟩ do
    throw (IO.userError s!"unexpected intact predecessor certificate: {reprStr p}")
  IO.println "WriteThroughCache.vmem: original unit selected, state levels checked and certified as CHOOSE"

private def term (range index : String) : String :=
  s!"LET fold[k \\in {range}] ==
      IF k = 0 THEN wmem
      ELSE IF memQ[k][2].op = \"Rd\" THEN fold[{index}]
      ELSE [fold[{index}] EXCEPT ![memQ[k][2].adr] = memQ[k][2].val]
    IN fold[Len(memQ)]"

private def fixture (expression : String) (standard : String := "Naturals, Sequences")
    (extra : String := "") : IO Surface.Module := do
  let extendsLine := if standard.isEmpty then "" else s!"EXTENDS {standard}\n"
  fromResult (Surface.Parser.parseModule
    s!"---- MODULE Fixture ----\n{extendsLine}VARIABLES wmem, memQ\n{extra}\nvmem == {expression}\n====")

private def controls : IO Unit := do
  let range := "0 .. Len(memQ)"
  let checkText := fun source => check source "fixture" standardImports 32 (.ident "vmem")
  discard <| fromResult (checkText (← fixture (term range "k-1")))
  for wrongIndex in ["k-0", "k < 1"] do
    match checkText (← fixture (term range wrongIndex)) with
    | .error (.unsupportedPredecessor _) => pure ()
    | other => throw (IO.userError s!"expected to reject predecessor index {wrongIndex}: {other.isOk}")
  let rogue ← fixture (term range "k-1") "Sequences" "a-b == a\na..b == {a,b}"
  match check rogue "fixture" [("Sequences", Sequences.sequencesId)] 32 (.ident "vmem") with
  | .error (.unsupportedPredecessor _) => pure ()
  | .error other => throw (IO.userError s!"expected predecessor diagnostic, got {reprStr other}")
  | .ok _ => throw (IO.userError "expected to reject same-spelled local operators")
  for (expression, name) in [(term "fold" "k-1", "fold"), ("LET fold[k \\in {0}] == k IN k", "k")] do
    match checkText (← fixture expression) with
    | .error (.resolution ⟨_, .unknownName (.ident missing)⟩) =>
      unless missing == name do throw (IO.userError s!"expected an unresolved {name}, got {missing}")
    | _ => throw (IO.userError s!"expected {name} to be out of scope")
  IO.println "WriteThroughCache.vmem controls: alpha-renaming, resolved subtraction, strict predecessor and lexical scope"

private def selectionControls : IO Unit := do
  let fixtureRoot := "fixture"
  let inputs (source : Surface.Module) : Registry := [(fixtureRoot, .parsed source [])]
  let source ← fixture "Earlier" "" "Earlier == 0"
  let selected ← fromResult (resolveOperatorWith .namedFunctionSyntax (inputs source) fixtureRoot 2)
  let .error ⟨site, .missingSummary target⟩ := Levels.checkSelectedOperator selected
    | throw (IO.userError "selected levels should reject a skipped operator body")
  unless site == ⟨fixtureRoot, [.unit 2, .body]⟩ &&
      target == .declared ⟨fixtureRoot, [.unit 1]⟩ && !(Levels.check selected).isOk do
    throw (IO.userError "selection must preserve the skipped declaration but withhold its summary")
  let duplicate ← fixture "0" "" "vmem == 0"
  expectResolutionError (resolveOperatorWith .namedFunctionSyntax (inputs duplicate) fixtureRoot 2)
    ⟨fixtureRoot, [.unit 2]⟩ (.conflictingName (.ident "vmem") (.declared ⟨fixtureRoot, [.unit 1]⟩))
  let anonymous ← fixture "0" "" "INSTANCE Other"
  expectResolutionError (resolveOperatorWith .namedFunctionInstanceSyntax (inputs anonymous) fixtureRoot 2)
    ⟨fixtureRoot, [.unit 1]⟩ (.unsupported .selectionScope)
  IO.println "Operator selection controls: skipped body, duplicate name and unknown import scope rejected"

private def checkOperatorCase (dir : System.FilePath) (name expected : String) : IO Unit := do
  let names := ["OpParameters", "OpLeaf", "OpHidden", "OpConstLeaf", "OpTemporalLeaf", name]
  let registry ← names.mapM fun id => do
    let mod ← parse dir id
    return (id, ModuleInput.parsed mod (names.map fun dependency => (dependency, dependency)))
  let result := Resolution.Instances.check registry name
  let parameter : BindingId := .declared ⟨"OpParameters", [.unit 0, .member 0]⟩
  let substitution (unit : Nat) : Site := ⟨name, [.unit unit, .substitution 0]⟩
  let accepted ← match result, expected with
    | .ok checked, "action" => do
      let mod ← moduleAt checked.registry name
      let explicit := name == "OpGood"
      let unit := if explicit then 2 else 1
      let site : Site := ⟨name, [.unit unit]⟩
      let replacement := if explicit then BindingId.declared ⟨name, [.unit 1]⟩ else parameter
      let origin := if explicit then substitution unit else site
      let some (.operatorBinding actualSite captured) :=
          (checked.instanceAt site).bind (fun plan => plan.substitutions.lookup parameter)
        | pure false
      if explicit then
        unless mod.referenceAt origin.path == some ⟨replacement, .operatorArgument⟩ do
          throw (IO.userError s!"{name}: missing explicit RHS reference")
      pure <| actualSite == origin && captured == replacement &&
        checked.levels.expressionAt ⟨name, [.unit (unit + 1), .body]⟩
          == some (.fixed .action)
    | .error (.resolution ⟨site, .operatorArgumentMismatch 1 [.expression, .expression]⟩), "arity" =>
      pure (site == substitution 2)
    | .error (.resolution ⟨site, .unknownName (.ident "Secret")⟩), "visibility" =>
      pure (site == substitution 1)
    | .error (.levels ⟨site, .substitutionLevel target .constant .state⟩), "level" =>
      pure (site == substitution 2 && target == parameter)
    | .error (.levels ⟨site, .operatorSubstitutionProfile id⟩), "profile" =>
      let unit := if name == "OpActionCap" then 2 else 1
      pure (site == substitution unit && id == .declared ⟨name, [.unit (unit - 1)]⟩)
    | _, _ => pure false
  unless accepted do
    let verdict := match result with | .ok _ => "accepted" | .error error => reprStr error
    throw (IO.userError s!"{name}: expected {expected}, got {verdict}")

private def checkCallCase (dir : System.FilePath) (name expected : String) : IO Unit := do
  let names := ["Naturals", "Sequences", name]
  let registry ← names.mapM fun id => do
    let mod ← parse dir id
    return (id, ModuleInput.parsed mod [("Naturals", "Naturals"), ("Sequences", "Sequences")])
  let source ← parse dir name
  let out : Site := ⟨name, [.unit (source.units.length - 1), .body]⟩
  let result := (resolveWith .namedFunctionInstanceSyntax registry name).map Levels.check
  let correct : Bool := match result, expected with
    | .ok (.ok checked), "state" => checked.expressionAt out == some (.fixed .state)
    | .ok (.ok checked), "action" => checked.expressionAt out == some (.fixed .action)
    | .ok (.error ⟨site, .failedRequirement requirement⟩), "cap" =>
      let arg := out.child (.argument (if name == "CallSelectCap" then 1 else 0))
      let verdict : Site × Site × Levels.Condition := match name with
        | "CallFixedCap" => (out, ⟨name, [.unit 1, .body, .operand 0]⟩,
          Levels.Condition.atMost (.fixed .temporal) .action)
        | "CallOperatorCap" => (out, ⟨name, [.unit 1, .body, .operand 0]⟩,
          .atMost (.fixed .action) .state)
        | "CallUnused" =>
          let inner := (arg.child .body).child (.operand 0)
          (inner, inner, .atMost (.fixed .action) .state)
        | _ => (out, (arg.child .body).child (.operand 0), .atMost (.fixed .action) .state)
      let (expectedSite, origin, condition) := verdict
      site == expectedSite && requirement == ⟨origin, condition⟩
    | .error ⟨site, .operatorArgumentMismatch 1 [.expression, .expression]⟩, "arity" =>
      site == out.child (.argument 0)
    | .error ⟨site, .operatorArgumentMismatch 1 [.operator 1]⟩, "slots" =>
      site == out.child (.argument 0)
    | _, _ => false
  unless correct do
    let actual := match result with
      | .ok (.ok checked) => reprStr (checked.expressionAt out)
      | .ok (.error error) => reprStr error
      | .error error => reprStr error
    throw (IO.userError s!"{name}: expected {expected}, got {actual}")

private def checkOperatorCases (dir : System.FilePath) : List String → IO Unit
  | [] => pure ()
  | name :: expected :: rest => do
    if expected.startsWith "call-" then
      checkCallCase dir name (expected.drop 5).toString
    else
      checkOperatorCase dir name expected
    checkOperatorCases dir rest
  | _ => throw (IO.userError "expected operator case and verdict pairs")

open Lean in
run_cmd do
  let declarations := [``predecessor_key, ``CheckedVMem.eval_eq_choose_apply_len,
    ``CheckedVMem.eval_eq_vmem, ``NamedFunctions.Definition.existsUnique_fixedPoint,
    ``NamedFunctions.vmem_eq_choose_apply_len, ``qlen_holds_iff, ``Assumptions.lower,
    ``Assumptions.Obligation.holds, ``resolveWith, ``resolveAssumptionWith, ``Levels.check,
    ``Levels.checkSelectedAssumption, ``Levels.Condition.holds, ``Levels.OperatorSummary.instantiate]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ allowed) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Axiom audit passed for {declarations.length} level, vmem and QLen declarations"

public def main (args : List String) : IO Unit := do
  let dir :: revision :: cases := args
    | throw (IO.userError "expected the pinned TLA+ source directory and revision")
  unless revision == Sequences.revision do
    throw (IO.userError "pinned source revision differs from the standard interpretation")
  let source ← parse dir "WriteThroughCache"
  let [(unit, index)] := source.units.zipIdx.filter (fun
    | (.definition (.operator .ordinary (.ident "vmem" []) _), _) => true
    | _ => false)
    | throw (IO.userError "expected exactly one vmem definition")
  unless index == 12 do throw (IO.userError "unexpected vmem unit index")
  checkIntact dir source index
  checkProjection unit
  controls
  selectionControls
  checkOperatorCases dir cases
  IO.println s!"Parsed operator application and substitution regressions passed ({cases.length / 2} roots)"
