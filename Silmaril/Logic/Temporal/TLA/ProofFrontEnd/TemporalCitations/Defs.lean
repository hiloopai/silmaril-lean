module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Defs
public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Defs

/-! # Temporal invariant leaves that cite a theorem imported through INSTANCE

TLA+ Version 2 §7.7: a proof that uses `I!T`, which asserts
`ASSUME Ā₁, …, Āₖ PROVE T̄`, must prove each `Āᵢ`. This opt-in bridge reads
one admitted leaf of a temporal invariant proof (`TemporalInvariant.extract`),
for example

```
<1>1. Init => Inv
  BY ONLY I!Imp, Fact DEF Init, Inv
```

and replays its citation in the binding environment the proof is lowered in.

* **Executable reading** (`readLeaf`, `companion`, `certifyLeaf`). It reads the
  step's source proof, which must be a `BY` leaf citing exactly one `P!…!Q!T`
  and otherwise only named host `ASSUME`s declared before the theorem. The
  citation is replayed by `InstanceTheorems.importTheorem` in `companion`: the
  projected module of `TemporalInvariant.Plan.project`, with every unit at its
  index, in which each named `ASSUME N == F` reads as the definition `N == F`.
  Each WITH replacement must be declared before the cited `INSTANCE`. Each cited
  fact is lowered in the same checked environment. Its folded view must keep
  no definition outside the leaf's `DEF`. Every imported premise must equal a
  cited fact as an expanded term. This reading proves nothing.
* **Kernel-checked transport** (`Citation.goal_holds`,
  `Citation.sound_initial`, `Citation.sound_preserve` in `Thms`). For every
  `Citation`, the cited facts give the imported premises, and
  `InstanceTheorems.Import.valid` gives the imported goal. The invariant rule
  of `TemporalInvariant.Certificate` then needs evidence for the cited leaf
  from the imported goal at every rigid environment, so the cited facts, which
  hold only at the given one, cannot replace the goal.

Only `P!…!T` citations whose premises are all cited module assumptions are
admitted. Local hypotheses, earlier steps or theorems, premises that need
inference, `USE`d facts and citations in nested proofs are outside this
bridge. Whether the leaf follows from the imported goal is not checked here:
that needs separately supplied Lean evidence. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations

open Resolution DataElab InstanceTheorems TemporalInvariant

universe u

public section

/-- Which step of a temporal invariant proof the cited leaf proves. -/
inductive Position where
  | initial
  | preserve
  deriving DecidableEq, Repr

/-- The source of a cited leaf: its step, `ONLY`, the imported theorem `T`
reached through `path`, the unit of the `INSTANCE` at the head of `path`, the
cited host assumptions with their units, and the leaf as `extract` records it. -/
structure Source where
  label : String
  position : Position
  only : Bool
  path : List Surface.Ident
  name : Surface.Ident
  instanceUnit : Nat
  facts : List (Surface.Ident × Nat)
  leaf : Leaf
  deriving DecidableEq, Repr

/-- The recorded leaf is a `BY` leaf with this `ONLY` flag that cites the
imported theorem and every listed host fact. -/
@[expose] def Source.cited (source : Source) : Bool :=
  match source.leaf with
  | .byFacts only facts _ =>
    only == source.only && facts.contains (instanceCitationText source.path source.name) &&
      source.facts.all (facts.contains ·.1)
  | _ => false

/-- A source leaf of a temporal invariant proof whose citation was replayed in
the binding environment of the proof. `facts` are the cited host assumptions,
lowered there in citation order. Every imported premise is one of them. -/
structure Citation where
  private mk ::
  source : Source
  imported : Import
  facts : List Proposition
  cited : source.cited = true
  /-- The imported theorem is the cited one. -/
  named : imported.obligation.name = some source.name
  premises : ∀ premise ∈ imported.host.premises,
    ∃ fact ∈ facts, renames some fact.term premise.term = true

/-- The plain data of a citation, for quotation. -/
structure View where
  source : Source
  premises : List Proposition
  goal : Proposition
  facts : List Proposition

@[expose] def Citation.view (citation : Citation) : View :=
  ⟨citation.source, citation.imported.host.premises, citation.imported.host.goal, citation.facts⟩

inductive Diagnostic where
  | extract (error : TemporalInvariant.Diagnostic)
  /-- No step of the proof has this label. -/
  | unknownStep (label : String)
  /-- The step's proof is not a `BY` leaf. -/
  | notLeaf (label : String) (leaf : Leaf)
  /-- The leaf cites no imported theorem, or more than one. -/
  | citations (label : String) (count : Nat)
  /-- The fact at this index is neither `P!…!T` with `P` a named nullary
  `INSTANCE` before the theorem nor a named `ASSUME` before it. -/
  | unsupportedFact (label : String) (index : Nat)
  | library (error : ProofFrontEnd.Diagnostic)
  | host (error : Resolution.Instances.Diagnostic)
  | importing (error : InstanceTheorems.Diagnostic)
  /-- A WITH replacement is not declared before the cited `INSTANCE`. -/
  | laterReplacement (replacement : BindingId)
  | missingFact (name : Surface.Ident)
  | lowering (name : Surface.Ident) (error : Endpoints.Diagnostic)
  /-- The cited fact keeps a source definition that the leaf does not `DEF`. -/
  | foldedFact (name : Surface.Ident)
  /-- The imported premise at this index is no cited fact. -/
  | undischarged (index : Nat)
  deriving Repr

section Reading

private def namedBefore (source : Surface.Module) (before : Nat)
    (select : Surface.ModuleUnit → Option Surface.Ident) : List (Surface.Ident × Nat) :=
  (source.units.take before).zipIdx.filterMap fun (unit, index) =>
    (select unit).map (·, index)

private def instanceName : Surface.ModuleUnit → Option Surface.Ident
  | .definition (.namedInstance _ name [] _) => some name
  | _ => none

private def assumptionName : Surface.ModuleUnit → Option Surface.Ident
  | .assumption (some name) _ => some name
  | _ => none

private def segmentName : Surface.Selector → Option Surface.Ident
  | .named (.ident name) [] => some name
  | _ => none

private def citedName : Surface.Citation → Option Surface.Ident
  | .expr (.ref (.operator (.ident name)) [] []) => some name
  | _ => none

/-- Read the source proof of the step `label` of `plan`. It must be a `BY` leaf
whose facts are one imported theorem `P!…!Q!T`, with `P` a named nullary
`INSTANCE` before the theorem, and named host `ASSUME`s before the theorem. -/
def readLeaf (source : Surface.Module) (plan : Plan) (label : String) : Except Diagnostic Source := do
  let (step, position) ←
    if plan.initial.label = label then pure (plan.initial, Position.initial)
    else if plan.preserve.label = label then pure (plan.preserve, Position.preserve)
    else throw (.unknownStep label)
  let some (.theoremDecl ⟨_, _, some (.steps steps _ _)⟩) := source.units[plan.theoremUnit]?
    | throw (.unknownStep label)
  let some ⟨_, .assert _ (some (.byFacts only citations))⟩ := steps[step.position]?
    | throw (.notLeaf label step.leaf)
  let instances := namedBefore source plan.theoremUnit instanceName
  let assumptions := namedBefore source plan.theoremUnit assumptionName
  let mut imported := []
  let mut facts := []
  for (citation, index) in citations.facts.zipIdx do
    if let some name := citedName citation then
      let some unit := assumptions.lookup name | throw (.unsupportedFact label index)
      facts := facts ++ [(name, unit)]
    else
      let .expr (.ref (.operator (.ident head)) [] segments) := citation
        | throw (.unsupportedFact label index)
      let some unit := instances.lookup head | throw (.unsupportedFact label index)
      let some names@(_ :: _) := segments.mapM segmentName | throw (.unsupportedFact label index)
      let some name := names.getLast? | throw (.unsupportedFact label index)
      imported := (head :: names.dropLast, name, unit) :: imported
  let [(path, name, instanceUnit)] := imported | throw (.citations label imported.length)
  return ⟨label, position, only, path, name, instanceUnit, facts, step.leaf⟩

/-- The host module in which a citation is replayed and the proof is lowered:
`plan.project source`, in which each named `ASSUME N == F` and each other
named `THEOREM N == F` reads as the nullary definition `N == F`, every other
theorem loses its proof, and each `USE` or `HIDE` becomes the
anonymous proof-free theorem `TRUE`. Every unit keeps its index. -/
def companion (plan : Plan) (source : Surface.Module) : Surface.Module :=
  let projected := plan.project source
  let named := fun name body => Surface.ModuleUnit.definition (.operator .ordinary (.ident name []) body)
  { projected with units := projected.units.map fun unit => match unit with
      | .assumption (some name) body | .theoremDecl ⟨some name, .expr body, _⟩ => named name body
      | .theoremDecl ⟨name, statement, _⟩ => .theoremDecl ⟨name, statement, none⟩
      | .directive _ => .theoremDecl ⟨none, .expr (.ref (.operator (.ident "TRUE")) [] []), none⟩
      | unit => unit }

/-- The checked environment of `companion`, with the library's statement view
registered under its module name as `importTheorem` registers it. The temporal
statement and steps are lowered from its registry. -/
def checkCompanion (library : String) (registry : Registry) (imports : ImportMap) (plan : Plan)
    (source : Surface.Module) (maxDepth : Nat := 64) :
    Except Diagnostic Resolution.Instances.CheckedInstances := do
  let (_, view) ← (prepareWithView library maxDepth).mapError .library
  (Resolution.Instances.check ((view.module.name, .parsed view.module []) ::
    (source.name, .parsed (companion plan source) imports) :: registry) source.name).mapError .host

private def declaredBefore (host : ModuleId) (before : Nat) : BindingId → Bool
  | .declared ⟨moduleId, .unit index :: _⟩ => moduleId == host && index < before
  | _ => false

/-- Operator definitions before `before` with their units and arities. -/
private def operatorDefinitions (source : Surface.Module) (before : Nat) :
    List (Surface.Ident × Nat × Nat) :=
  (source.units.take before).zipIdx.filterMap fun (unit, index) => match unit with
    | .definition (.operator _ (.ident name parameters) _) => some (name, index, parameters.length)
    | _ => none

/-- The leaf's `DEF` names. -/
private def leafDefinitions : Leaf → List String
  | .byFacts _ _ defs => defs
  | _ => []

/-- Read the leaf `label` of the temporal invariant proof `theoremName` in
`source`, replay its citation in `companion` and lower its cited facts there.
`registry` supplies the modules between the host and the library. -/
def certifyLeaf (library : String) (registry : Registry) (imports : ImportMap)
    (source : Surface.Module) (theoremName label : String) (maxDepth : Nat := 64) :
    Except Diagnostic (Plan × Citation) := do
  let plan ← (extract source theoremName).mapError .extract
  let leaf ← readLeaf source plan label
  let host := source.name
  let hostRegistry := (host, .parsed (companion plan source) imports) :: registry
  let imported ← (importTheorem library hostRegistry host leaf.path leaf.name maxDepth).mapError
    .importing
  if let some (_, late) := imported.substitution.find?
      (!declaredBefore host leaf.instanceUnit ·.2) then
    throw (.laterReplacement late)
  let checked ← checkCompanion library registry imports plan source maxDepth
  -- The folded view keeps every earlier source operator definition outside `DEF`.
  let unfolded := leafDefinitions leaf.leaf
  -- Named ASSUMEs and theorems are definitions of the companion, so they count.
  let kept := (operatorDefinitions (companion plan source) plan.theoremUnit).filterMap fun (name, unit, arity) =>
    if unfolded.contains name then none else some (BindingId.declared ⟨host, [.unit unit]⟩, arity)
  let signature : ExternalSignature := fun id => List.lookup id kept
  let facts ← leaf.facts.mapM fun (name, _) => do
    let some binding := (checked.registry.moduleAt host).bind (·.bindingAt (.ident name))
      | throw (.missingFact name)
    let fact ← (DataElab.Instances.lowerState checked noPrimitives maxDepth binding.id).mapError
      (.lowering name)
    let folded := (DataElab.lowerDefinitionKeeping checked.registry signature maxDepth
      (fun id => (List.lookup id kept).isSome) binding.id).toOption
    unless folded.any (InstanceCitations.plain ·.term) do throw (.foldedFact name)
    return fact
  let discharged := fun (premise : Proposition) =>
    facts.any fun fact => renames some fact.term premise.term
  if found : imported.host.premises.all discharged then
    if cited : leaf.cited then
      if named : imported.obligation.name = some leaf.name then
        return (plan, ⟨leaf, imported, facts, cited, named, fun premise member => by
          have := List.all_eq_true.mp found premise member
          simpa [discharged, List.any_eq_true] using this⟩)
      else throw (.citations label 0)
    else throw (.citations label 0)
  else throw (.undischarged (imported.host.premises.findIdx (!discharged ·)))

end Reading

/-- The data interpretation that a temporal interpretation of the empty
external signature fixes for constant-level propositions. -/
@[expose] def proofModel {V : Type u} (I : Temporal.Interpretation V noPrimitives) :
    ProofFrontEnd.Interpretation V :=
  ⟨I.data, I.booleans⟩

variable {statement initialStep : Temporal.Form noPrimitives} {preserveStep : Temporal.Predicate noPrimitives}

/-- `citation` is a leaf of `certificate` at `position`: its source leaf is one
of the certificate's recorded leaves. -/
structure Citation.Binds (citation : Citation)
    (certificate : Certificate statement initialStep preserveStep) (position : Position) : Prop where
  position_eq : citation.source.position = position
  leaf_mem : (citation.source.label, citation.source.leaf) ∈ certificate.leaves

end

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations
