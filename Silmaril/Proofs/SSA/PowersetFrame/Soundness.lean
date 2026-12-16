module

public import Silmaril.SSA.PowersetFrame.Defs

/-! # Specialization with neither frame nor extensionality

This follows the specialization of PowersetC1.Finite.Proof. The
simulation square can now involve instructions. Its premises are
used at the same parameter and environment as the conclusion.
-/

public section

namespace Silmaril.SSA.PowersetFrame.Proofs

open _root_.SSA AssertionPowerset PowersetC1.Finite PowersetNormal

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {I : Type} {t s : LTm S Γ L P}
    {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{0} C} {effects : Bool} {G : C.Schemas}

private theorem dropStep {A : S.Ty} (γ : C.Env Γ) (y : C.impl.ty A) (x : C.Arg P) :
    Spec.Step (C := C) ⟨t.wk (B := A), (γ, y), x⟩ ⟨t, γ, x⟩ := by
  have h := Spec.Step.ren (C := C) (γ := (γ, y)) (x := x) (Ren.wk (A := A)) t
  rw [Interp.ren_wk] at h
  exact h

theorem specialize
    (ok : ∀ {I Γ L} (a b : Reg S Γ L) (W : Pred C I Γ .reg) R,
      Ax a b W R → fromSchemas C G a b W R)
    (h : Free C Ax effects t s U Q) : ∀ i γ x,
      C.EqDer G false false ⟨t, γ, x⟩ ⟨s, γ, x⟩ (U i γ x) (Q i γ) := by
  intro i γ x
  induction h with
  | refl d => exact .refl (Spec.der_iff.mpr (le_need d.typing i γ x))
  | symm _ ih => exact .symm (ih i γ x)
  | trans _ _ hf hg => exact .trans (hf i γ x) (hg i γ x)
  | conseq _ a b ih => exact .conseq (ih i γ x) (a i γ x) (b i γ)
  | union _ _ ht hs =>
    refine .cover fun y hy => ?_
    cases hy with
    | inl h => exact .conseq (ht i γ x) (Set.singleton_subset_iff.mpr h) le_rfl
    | inr h => exact .conseq (hs i γ x) (Set.singleton_subset_iff.mpr h) le_rfl
  | existsGhost _ ih => exact (Spec.eq_union _).mpr (fun y => ih (i, y) γ x)
  | existsData _ ih =>
    refine (Spec.eq_union _).mpr fun y => ?_
    have e := ih i (γ, y) x
    obtain ⟨a, b⟩ := Spec.eqder_typed e
    exact .trans (.symm (.step (dropStep γ y x) a)) (.trans e (.step (dropStep γ y x) b))
  | empty => exact .cover fun _ k => k.elim
  | fst _ ih => exact Spec.lift_steps (.fst _) (.fst _) (ih i γ (.inl x))
  | snd _ ih => exact Spec.lift_steps (.snd _) (.snd _) (ih i γ (.inr x))
  | pair _ _ ht hs =>
    cases x with
    | inl y => exact Spec.lift_steps (.left ..) (.left ..) (ht i γ y)
    | inr y => exact Spec.lift_steps (.right ..) (.right ..) (hs i γ y)
  | lam _ ih => exact Spec.lift_steps (.lam _) (.lam _) (ih i (γ, x) .unit)
  | app e _ ih =>
    apply Spec.lift_steps (.app ..) (.app ..)
    rw [← e]
    exact ih i γ _
  | let_ e _ ih =>
    apply Spec.lift_steps (.let_ ..) (.let_ ..)
    rw [← e]
    exact .conseq (ih i _ .unit) (fun _ h => ⟨h, rfl⟩) le_rfl
  | letpair e _ ih =>
    apply Spec.lift_steps (.letpair ..) (.letpair ..)
    rw [← e]
    exact .conseq (ih i _ .unit) (fun _ h => ⟨h, rfl⟩) le_rfl
  | @case _ _ _ _ _ _ _ v w _ _ _ _ e _ _ ht hs =>
    cases s : C.interp.interpP v γ with
    | inl y =>
      apply Spec.lift_steps (.caseL _ _ _ s) (.caseL _ _ _ (e ▸ s))
      exact .conseq (ht i (γ, y) .unit) (fun _ h => ⟨h, s⟩) le_rfl
    | inr y =>
      apply Spec.lift_steps (.caseR _ _ _ s) (.caseR _ _ _ (e ▸ s))
      exact .conseq (hs i (γ, y) .unit) (fun _ h => ⟨h, s⟩) le_rfl
  | op a e _ ih =>
    exact .op (a.ghost i γ) (a.frame i γ) (by rw [e]) (fun y => ih i (γ, y) .unit)
  | slet _ _ hs ht => exact .slet _ (ht i γ x) (hs i γ)
  | fix _ _ hs ht => exact .fix _ _ (hs i γ) (ht i γ)
  | plain p d _ => exact .step (.plain p) (Spec.der_iff.mpr (le_need d.typing i γ x))
  | zero v => exact (C.interp.interpP v γ).elim
  | rewrite r v w p d _ =>
    exact Spec.eq_remove_frame (Spec.proves_rewrite r v w (fun δ _ => p i δ)
      (specialize_typing d.typing i) γ x)
  | sim _ s t d h _ _ ih =>
    exact .sim _ _ _ (fun y => Spec.der_iff.mpr (le_need s.typing i γ y))
      (fun y => Spec.der_iff.mpr (le_need t.typing i γ y))
      (fun y => Spec.der_iff.mpr (le_need d.typing i γ y))
      (fun y => Spec.der_iff.mpr (le_need h.typing i γ y)) (ih i γ)
  | given a dt ds =>
    obtain ⟨F, e, incl⟩ := ok _ _ _ _ a i γ
    exact .schema e incl (Spec.der_iff.mpr (le_need dt.typing i γ x))
      (Spec.der_iff.mpr (le_need ds.typing i γ x))

end Silmaril.SSA.PowersetFrame.Proofs
