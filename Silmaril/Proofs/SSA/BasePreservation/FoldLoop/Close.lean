module

public import Silmaril.Proofs.SSA.BasePreservation.FoldLoop.Union

/-! Commute a hidden argument with the variant. The order is independent
of that argument, so the witness itself does not have to be ranked. -/

public section
namespace SSA.BasePreservation.FoldLoop.Proofs
open Ref Nom SSA.Std BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l i k : sig.LTy}
  {S : Specs (model N)} {m : Mode} {L : LTyR (model N) Γ l} {A B : sig.Ty}
  {s : RTm (model N) Γ l (.lab i)} {t : RTm (model N) Γ (.prod i k) (.lab k)}

private theorem skip (t : RTm (model N) Γ l (.lab k)) :
    ((t.wk (A := A)).wk (A := B)).subst (Subst.ofRen Ren.swap) = (t.wk (A := B)).wk (A := A) := by
  simp only [wk_eq_subst, subst_subst]
  congr 1
  funext _ x
  simp only [Subst.comp, Subst.ofRen, Tm.subst, Tm.up_pure, Ren.wk, Ren.swap]

private theorem at_swap (M : LTyR (model N) (B :: A :: Γ) k)
    (γ : (model N).env Γ) (a : (model N).ty A) (b : (model N).ty B) (x : (model N).lab k) :
    (M.substS (Subst.ofRen Ren.swap)).at ((γ, b), a) x = M.at ((γ, a), b) x := by
  rw [at_sub, Model.substEnv_ofRen, Model.renEnv_swap]

theorem close {M : LTyR (model N) (A :: Γ) k} (h : Ranked S m L.wk s.wk t.wk M) :
    Ranked S m L s t M.ex := by
  obtain ⟨R, K, V, d, b, a⟩ := h
  let σ : Subst (R.sort :: A :: Γ) (A :: R.sort :: Γ) := Subst.ofRen Ren.swap
  let U := (V.substS σ).ex
  have incl (γ : (model N).env Γ) z j x : V.at ((γ, z), j) x ⊆ U.at (γ, j) x := by
    intro w hw
    rw [show U = (V.substS σ).ex from rfl, LTyR.at_ex]
    refine ⟨z, ?_⟩
    rwa [at_swap]
  refine ⟨R, K.ex, U, hide d, ?_, ?_⟩
  · have e := map b σ
    rw [skip] at e
    refine hide (exits e ?_)
    rintro ⟨⟨γ, j⟩, z⟩ x w hw
    rw [at_swap] at hw
    rw [LTyR.at_wk]
    cases x with
    | inl x =>
      simp only [LTyR.at, LTyR.at_wk] at hw ⊢
      rw [LTyR.at_ex]
      exact ⟨z, hw⟩
    | inr x =>
      simp only [LTyR.at] at hw ⊢
      rw [LTyR.at_lower R.rel R.perm V (γ, z) j x] at hw
      rw [LTyR.at_lower R.rel R.perm U γ j x]
      obtain ⟨n, hn, hv⟩ := hw
      exact ⟨n, hn, incl γ z n x hv⟩
  · intro γ x w hw
    rw [LTyR.at_ex] at hw ⊢
    obtain ⟨z, hz⟩ := hw
    have hv := a (γ, z) x hz
    rw [LTyR.at_ex] at hv
    obtain ⟨j, hj⟩ := hv
    exact ⟨j, incl γ z j x hj⟩

end SSA.BasePreservation.FoldLoop.Proofs
