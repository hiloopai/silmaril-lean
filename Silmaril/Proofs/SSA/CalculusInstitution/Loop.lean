module

public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

public section

namespace Silmaril.Proofs.SSA.CalculusInstitution

open _root_.SSA

/-- A finite run must take the left exit somewhere. -/
theorem noExit {A B D : Type} (g : D × A → Set (B ⊕ A)) (d : D) (a : A) (b : B)
    (h : ∀ a b, Sum.inl b ∉ g (d, a)) : ¬ TypeModel.Rel.Run g d a b := by
  intro r
  induction r with
  | done h' => exact h _ _ h'
  | step _ _ ih => exact ih

theorem loop_ne_return {S : Sig} (I : Interp S TypeModel.rel.{0}) :
    I.interp (Tm.iter .unit (.inr .unit) : Tm S .imp [] .unit) ≠ I.interp (ε := .imp) .unit := by
  intro h
  have hit : PUnit.unit ∈ I.interp (Tm.iter .unit (.inr .unit) : Tm S .imp [] .unit) .unit := by
    rw [h]
    exact Eq.refl PUnit.unit
  obtain ⟨a, _, r⟩ := hit
  apply noExit _ _ a _ _ r
  rintro _ _ ⟨_, _, hf⟩
  cases hf

end Silmaril.Proofs.SSA.CalculusInstitution
