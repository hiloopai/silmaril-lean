module

public import Silmaril.Logic.Milawa.RulePremises.Defs

public section

namespace Silmaril.Milawa.Proofs
universe u v

variable {Formula : Type u} {Proof : Formula → Type v} [DecidableEq Formula]

theorem find_isSome {available : List Formula} (proofs : ProofList Proof available)
    (claim : Formula) : (proofs.find claim).isSome = true ↔ claim ∈ available := by
  induction proofs with
  | nil => simp [ProofList.find]
  | @cons f fs witness rest ih =>
    by_cases h : f = claim
    · simp [ProofList.find, h]
    · simp [ProofList.find, h, Ne.symm h, ih]

theorem select_isSome {available : List Formula} (proofs : ProofList Proof available)
    (needed : List Formula) :
    (proofs.select needed).isSome = true ↔ ∀ f ∈ needed, f ∈ available := by
  induction needed with
  | nil => simp [ProofList.select]
  | cons f fs ih =>
    cases hf : proofs.find f with
    | none =>
      have h : f ∉ available := fun hm => by
        simpa [hf] using (find_isSome proofs f).mpr hm
      simp [ProofList.select, hf, h]
    | some witness =>
      have h : f ∈ available := (find_isSome proofs f).mp (by simp [hf])
      cases hs : proofs.select fs with
      | none =>
        have hn : ¬ (∀ g ∈ fs, g ∈ available) := fun hall => by
          simpa [hs] using ih.mpr hall
        simp [ProofList.select, hf, hs, hn]
      | some witnesses =>
        have ha : ∀ g ∈ fs, g ∈ available := ih.mp (by simp [hs])
        simpa [ProofList.select, hf, hs, h] using ha

theorem mem_keepLast (f : Formula) (goals : List Formula) :
    f ∈ keepLast goals ↔ f ∈ goals := by
  induction goals with
  | nil => simp [keepLast]
  | cons g gs ih =>
    by_cases h : g ∈ gs
    · simp only [keepLast, ite_eq_left h, ih, List.mem_cons]
      exact ⟨Or.inr, fun hg => hg.elim (fun e => e ▸ h) id⟩
    · simp [keepLast, h, ih]

theorem keepLast_nodup (goals : List Formula) : (keepLast goals).Nodup := by
  induction goals with
  | nil => simp [keepLast]
  | cons goal rest ih =>
    by_cases h : goal ∈ rest <;> simp [keepLast, h, ih, mem_keepLast]

theorem reuseResidual_isSome (premises : RulePremises Formula) (claim : Formula)
    (proofs : ProofList Proof premises.ordered) :
    (premises.reuseResidual claim proofs).isSome = true ↔ premises.residual = some claim := by
  rcases premises with ⟨residual, forced⟩
  cases residual with
  | none => simp [RulePremises.reuseResidual]
  | some residual =>
    change ProofList Proof (residual :: forced) at proofs
    cases proofs with
    | cons witness rest =>
      by_cases h : residual = claim <;> simp [RulePremises.reuseResidual, h]

theorem split_claims {F : Type u} {P : Type v}
    (premises : RulePremises F) (claim : P → F) (proofs : List P)
    (ordered : proofs.map claim = premises.ordered) :
    (premises.split proofs).1.map claim = premises.residual ∧
      (premises.split proofs).2.map claim = premises.forced := by
  cases premises with
  | mk residual forced =>
    cases residual with
    | none => exact ⟨rfl, ordered⟩
    | some goal =>
      cases proofs with
      | nil => simp [RulePremises.ordered] at ordered
      | cons proof rest =>
        simpa [RulePremises.ordered, RulePremises.split] using ordered

end Silmaril.Milawa.Proofs
