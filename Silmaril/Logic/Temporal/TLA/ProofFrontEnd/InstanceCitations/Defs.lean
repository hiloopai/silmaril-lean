module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Defs

/-! # Host proofs that cite a theorem imported through INSTANCE

TLA+ Version 2 §7.7: a host proof that uses the imported theorem `I!T`, which
asserts `ASSUME Ā₁, …, Āₖ PROVE T̄`, must prove each `Āᵢ`. This opt-in adapter
certifies a host theorem whose proof is a single `BY` leaf citing `I!T`: the
imported claim comes from `InstanceTheorems.importTheorem`, each substituted
premise is a usable fact of that leaf, and the goal is the imported goal. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations

open Resolution DataElab InstanceTheorems

public section

/-- A term with no external application, so a folded view that is `plain`
keeps no source definition folded. Constructs outside those that `renames`
compares are not `plain`. -/
@[expose] def plain {signature : ExternalSignature} : Term signature → Bool
  | .rigid _ | .witness _ | .numeral _ | .boolean _ | .booleanSet => true
  | .eq _ l r | .mem _ l r | .logic _ l r => plain l && plain r
  | .not a => plain a
  | .ite c y n => plain c && plain y && plain n
  | .quant _ _ none body => plain body
  | _ => false

/-- How one substituted premise is discharged in the host: by a module
assumption or a local hypothesis of the host obligation with the same
expanded term. -/
inductive Premise (obligation : Obligation) (premise : Proposition) : Type where
  | assumption (fact : Assumption) (inScope : fact ∈ obligation.assumptions)
      (same : renames some fact.proposition.term premise.term = true)
  | hypothesis (fact : LocalHypothesis) (inScope : fact ∈ obligation.hypotheses)
      (same : renames some fact.proposition.term premise.term = true)

/-- A host obligation proved by citing an imported theorem. Each premise of the
imported claim is discharged in the host obligation's context, and the imported
goal is the host goal. `instanceUnit` is the source unit of the host `INSTANCE`
at the head of the cited path. -/
structure Certificate (obligation : Obligation) where
  private mk ::
  imported : Import
  path : List Surface.Ident
  name : Surface.Ident
  instanceUnit : Nat
  premises : (premise : Proposition) → premise ∈ imported.host.premises → Premise obligation premise
  goal : renames some imported.host.goal.term obligation.goal.term = true

inductive Diagnostic where
  | prepare (error : ProofFrontEnd.Diagnostic)
  | unknownTheorem (name : Surface.Ident)
  /-- The theorem's proof is not a single `BY` leaf. -/
  | notLeaf (unit : Nat)
  /-- The leaf cites no imported theorem, or more than one. -/
  | citations (unit : Nat) (count : Nat)
  | importing (error : InstanceTheorems.Diagnostic)
  /-- A WITH replacement of the cited namespace is declared after its `INSTANCE`. -/
  | laterReplacement (unit : Nat) (replacement : BindingId)
  /-- The goal's folded view keeps a source definition, or the goal is not the
  imported goal. -/
  | goalMismatch (unit : Nat)
  /-- The premise at this index is not a usable fact of the leaf. -/
  | undischarged (unit : Nat) (index : Nat)
  deriving Repr

/-- A usable fact of the leaf that discharges `premise`. Only module assumptions
and local hypotheses whose folded view keeps no definition qualify. -/
def Premise.find (obligation : Obligation) (premise : Proposition) (usable : Usable)
    (views : LeafViews) : Option (Premise obligation premise) :=
  usable.facts.zipIdx.findSome? fun (fact, position) =>
    if !((views.citations[position]?).bind (·.conclusion)).any plain then none else
    match fact with
    | .assumption unit => do
      let ⟨fact, inScope⟩ ← obligation.assumptions.attach.find? (·.val.unit == unit)
      if same : renames some fact.proposition.term premise.term then
        return .assumption fact inScope same
      else none
    | .hypothesis label => do
      let ⟨fact, inScope⟩ ← obligation.hypotheses.attach.find? (·.val.label == some label)
      if same : renames some fact.proposition.term premise.term then
        return .hypothesis fact inScope same
      else none
    | _ => none

private def libraryReplacement (host : ModuleId) (before : Nat) : BindingId → Bool
  | .declared ⟨moduleId, .unit index :: _⟩ => moduleId == host && index < before
  | _ => false

/-- Certify `obligation`, a theorem of the host prepared by
`prepareWithInstances`, from its single `BY` leaf. The leaf must cite exactly
one imported theorem `P!…!Q!T`. The host registry receives the projected host
module with the kept `INSTANCE` definitions appended, so the import is replayed
in the binding environment the obligation was lowered in. Each WITH
replacement must be declared before the cited `INSTANCE`. Every imported
premise must be a usable fact of the leaf: `BY ONLY` keeps only the cited facts,
and the citation itself, an instantiated assumption and the namespace supply
none. -/
def certifyObligation (library : String) (registry : Registry) (imports : ImportMap)
    (view : StatementView) (declarations : List InstanceDeclaration) (obligation : Obligation)
    (maxDepth : Nat := 64) : Except Diagnostic (Certificate obligation) := do
  let .leaf (.byFacts ..) usable views := obligation.proof | throw (.notLeaf obligation.unit)
  let cited := usable.facts.filterMap fun
    | .instanceTheorem path name => some (path, name)
    | _ => none
  let [(path, name)] := cited | throw (.citations obligation.unit cited.length)
  let some declaration := declarations.find? (some ·.name == path.head?)
    | throw (.citations obligation.unit 0)
  let host := view.module.name
  let module := { view.module with units := view.module.units ++ declarations.map (·.definition) }
  let imported ← (importTheorem library ((host, .parsed module imports) :: registry) host path name
    maxDepth).mapError .importing
  if let some (_, late) := imported.substitution.find?
      (!libraryReplacement host declaration.before ·.2) then
    throw (.laterReplacement obligation.unit late)
  unless views.goal.any plain do throw (.goalMismatch obligation.unit)
  if goal : renames some imported.host.goal.term obligation.goal.term then
    let discharged := fun premise => (Premise.find obligation premise usable views).isSome
    if found : imported.host.premises.all discharged then
      return ⟨imported, path, name, declaration.unit, fun premise member =>
        (Premise.find obligation premise usable views).get
          (List.all_eq_true.mp found premise member), goal⟩
    else throw (.undischarged obligation.unit (imported.host.premises.findIdx (!discharged ·)))
  else throw (.goalMismatch obligation.unit)

/-- Prepare `host` with `prepareWithInstances` and certify its theorem `name`
with `certifyObligation`. -/
def certify (library : String) (registry : Registry) (imports : ImportMap) (host : String)
    (name : Surface.Ident) (maxDepth : Nat := 64) :
    Except Diagnostic ((obligation : Obligation) × Certificate obligation) := do
  let (context, view, declarations) ← (prepareWithInstances host maxDepth).mapError .prepare
  let some obligation := context.theorems.find? (·.name == some name)
    | throw (.unknownTheorem name)
  return ⟨obligation, ← certifyObligation library registry imports view declarations obligation
    maxDepth⟩

end

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations
