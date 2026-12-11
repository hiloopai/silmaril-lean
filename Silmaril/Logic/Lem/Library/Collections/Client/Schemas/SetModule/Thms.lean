module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.SetModule.Defs

/-! # Check coverage against every linked obligation in a module -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.SetModule
open Core Elaboration Development

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)

/-- Check the occurrence itself. A named lookup alone could select a different statement. -/
def occurrence (read : Reader b) (q : Obligation b.world) :
    Check (PLift (Shallow.originHolds q)) := do
  let some ⟨u,v,ok⟩ := read q.key | reject q.source.span s!"unrecognized {q.key}"
  let some ⟨eq⟩ := matches? b.world q.sentence u.claim.sentence
    | reject q.source.span s!"different statement at {q.key}"
  if yes : v then return ⟨(obligation_origin q).mp ((eq _).mpr (ok.mpr yes))⟩
  else reject q.source.span s!"refuted {q.key}"

/-- Refuse an empty selection, a missing proof, a changed statement or a refutation. -/
def verify (read : Reader b) (path : Key) : Check (PLift (Verified b path)) := do
  let qs := goals b path
  if present : qs ≠ [] then
    let all ← CrossTarget.checkAll (P := fun i => Shallow.originHolds (qs.get i))
      (fun i => occurrence b read (qs.get i)) (List.finRange qs.length)
    return ⟨present, fun q mem => by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
      exact all.down i (List.mem_finRange i)⟩
  else reject default s!"no selected claims in {path}"

variable {b} {path : Key}

/-- Selection is determined by the target and the original claim's annotations. -/
theorem Verified.atSource (v : Verified b path) {kind ts n e}
    (src : InSources fs path (.claim kind ts n e)) (on : selected r.target (claimTargets kind ts)) :
    ∃ q ∈ b.obligations, q.key = path ++ [n.val] ∧ q.kind = kind ∧ q.source = e ∧
      Shallow.originHolds q := by
  obtain ⟨q, mem, k, tag, body⟩ := b.claimed src on
  exact ⟨q, mem, k, tag, body, v.2 q (List.mem_filter.mpr ⟨mem, by simp [k]⟩)⟩

/-- Reuse the named HOL4 and Isabelle entailment theorems with this certificate. -/
def Verified.certificate (v : Verified b path) {key} (q : Shallow.NamedObligation b key)
    (owner : key.dropLast = path) : Certificate b key :=
  ⟨q, (obligation_origin q.claim).mpr (v.2 _ (List.mem_filter.mpr
    ⟨List.mem_of_find?_eq_some q.found, by simp [q.key_eq,owner]⟩))⟩

variable (v : Verified b path) {q : Obligation b.world} (mem : q ∈ goals b path)
include v mem

/-- Transfer each occurrence, including one that is not the first at its key.
The adapted contract fixes the linked interpretation. -/
theorem Verified.entails : (plain.room (adapted b)).Entails ∅ q.sentence :=
  (adapted_sentence b q.sentence).mpr ((obligation_origin q).mpr (v.2 q mem))

theorem Verified.hol4 (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj (adapted b)).Entails ∅ (HOL4.FromLem.Family.sentence V q.sentence) := by
  have h := (hol4_entails (adapted b) ∅ q.sentence V).mp (v.entails mem)
  erw [Set.image_empty] at h
  exact h

theorem Verified.isabelle :
    (Development.isabelle.I.obj (adapted b)).Entails ∅ (ToIsabelle.translate q.sentence) := by
  have h := (isabelle_entails (adapted b) ∅ q.sentence).mp (v.entails mem)
  erw [Set.image_empty] at h
  exact h

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.SetModule
