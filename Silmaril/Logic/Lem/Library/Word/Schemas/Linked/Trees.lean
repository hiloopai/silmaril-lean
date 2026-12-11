module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Alignment
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality

/-! # Meaning of the original Word and Machine_word claim trees -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked
open Elaboration
open Reconstruction.Expression.Read.Combined (Goal goal?)
variable {target : Surface.Target} {ss : Sources} (d : Standard.Linked target ss)

/-- Check the original syntax in each claim's lexical world. -/
def readable (fuel : Nat) : Bool :=
  d.development.obligations.all (fun q => !wordKey q.key || (goal? d q fuel).isSome)

variable {fuel : Nat}

theorem readable_at (ok : readable d fuel) {q : Obligation d.development.world}
    (mem : q ∈ d.development.obligations) (owner : wordKey q.key) : (goal? d q fuel).isSome := by
  simpa [owner] using List.all_eq_true.mp ok q mem

/-- On successful syntax, method, assertion and coverage checks, each
selected parsed occurrence has a true tree, including open lemmas. -/
theorem Certificate.trueTrees (x : Certificate d) (ok : (Observations.verify d).toOption.isSome)
    (all : complete d) (got : readable d fuel) {path kind ts n b}
    (src : InSources d.source.inputs path (.claim kind ts n b))
    (sel : Elaboration.selected target (claimTargets kind ts))
    (owner : path = ["Word"] ∨ path = ["Machine_word"]) :
    ∃ q ∈ d.development.obligations, q.key = path ++ [n.val] ∧ q.kind = kind ∧ q.source = b ∧
      ∃ u : Goal d q, goal? d q fuel = some u ∧ ∀ δ ρ, Goal.value u δ ρ = true := by
  obtain ⟨q, mem, k, typ, body, holds⟩ := x.allSources d ok all src sel owner
  have hit := readable_at d got mem (by rcases owner with rfl | rfl <;> simp [wordKey, k])
  exact ⟨q, mem, k, typ, body, _, (Option.some_get hit).symm, (Goal.holds_iff _).mp holds⟩

/-- A match of typed matrices gives equal open tree evaluations, even
if neither matrix holds universally. -/
theorem pairedTrees {h : Standard.Linked .hol ss} {i : Standard.Linked .isabelle ss} {types k}
    (m : Agreement.Selected.Match h i types k) (owner : wordKey k)
    (l : readable h fuel) (r : readable i fuel) :
    ∃ u : Goal h m.left.claim, ∃ v : Goal i m.right.claim,
      goal? h m.left.claim fuel = some u ∧ goal? i m.right.claim fuel = some v ∧
        HEq (Goal.value u) (Goal.value v) := by
  have a := readable_at h l (List.mem_of_find?_eq_some m.left.found) (m.left.key_eq.symm ▸ owner)
  have b := readable_at i r (List.mem_of_find?_eq_some m.right.found) (m.right.key_eq.symm ▸ owner)
  exact ⟨_, _, (Option.some_get a).symm, (Option.some_get b).symm, ((Goal.aligned_iff _ _ types).mp m.aligned).2⟩

open CrossTarget Reconstruction.Expression.Read
variable (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)

/-- Keys of ordinary word definitions, including jobs with inferred types. -/
def definitionKeys : List Key :=
  d.development.files.jobs.filterMap fun
    | .definition k .. => if wordKey k then some k else none
    | _ => none

def definitionSignature? (k : Key) (depth : Nat) : Option Elaboration.Signature :=
  d.development.files.jobs.attach.findSome? fun
    | ⟨.definition name _ spec _, mem⟩ =>
      if name == k then spec <|> (Combined.job? d mem depth).map (·.1) else none
    | _ => none

/-- The defining expression, including its location, is identical.
The names and symbols it uses are resolved separately in each link. -/
def SameDefinition (k : Key) : Prop :=
  ∃ sig, ∃ u : Combined.Certificate h k sig, ∃ v : Combined.Certificate i k sig,
    u.value.key = k ∧ v.value.key = k ∧ u.rhs = v.rhs ∧ HEq (Combined.denote u) (Combined.denote v)

def definitions (types : (world h).types = (world i).types)
    (t : Agreement.Selected.Table (world h) (world i)) (depth := 96) :
    Check (PLift (∀ k ∈ (definitionKeys h).filter (definitionKeys i).contains, SameDefinition h i k)) :=
  let common := (definitionKeys h).filter (definitionKeys i).contains
  let ps := t.load types common
  checkAll (fun k => do
    let some sig := definitionSignature? h k depth | reject default s!"missing signature {k}"
    let some pair := Compound.savedPair? ps.pairs types k | reject default s!"unmatched method {k}"
    let some z := Combined.publicPair? h i pair sig depth | reject default s!"unmatched defining expressions {k}"
    if rhs : z.val.1.rhs = z.val.2.rhs then
      return ⟨sig, z.val.1, z.val.2, z.property.1, z.property.2.1, rhs, z.property.2.2⟩
    else reject default s!"different source definitions {k}") common

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked
