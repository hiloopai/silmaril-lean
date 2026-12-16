module

public import Silmaril.SSA.DataImplementation.Ghosts.Defs

public section

namespace SSA.Ref.DataImplementation.Proofs

open Nom Machine ImplementationMaps

variable {𝔸 X Y W : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [NomSepAlg 𝔸 W]
  (e : X ≃ Y) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x) (P : Fam 𝔸 Y W)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem family_smul (π : FinPerm 𝔸) (Q : Fam 𝔸 Y W) :
    family e he (π • Q) = π • family e he Q := by
  ext x : 2
  simp only [family, Fam.smul_sat, he]

theorem family_support : supp (𝔸 := 𝔸) (family e he P) = supp P := by
  have h : family e.symm (Values.inv_smul e he) (family e he P) = P := by
    ext x : 2
    simp only [family, e.apply_symm_apply]
  apply Finset.Subset.antisymm (supp_map_subset _ (family_smul e he) P)
  simpa only [h] using
    supp_map_subset _ (family_smul e.symm (Values.inv_smul e he)) (family e he P)

theorem inhale_image (w : W) :
    inhaleSet P w = onExit e he '' inhaleSet (family e he P) w := by
  ext o
  constructor
  · rintro ⟨a, p, v, h, j, d, rfl⟩
    obtain ⟨b, rfl⟩ := e.surjective a
    refine ⟨_, ⟨b, p, v, h, j, ?_, rfl⟩, ?_⟩
    · simpa only [supp_prod, Values.support e he, family_support] using d
    · simp only [onExit_mk, supp_prod, Values.support e he, family_support]
  · rintro ⟨_, ⟨b, p, v, h, j, d, rfl⟩, rfl⟩
    refine ⟨e b, p, v, h, j, ?_, ?_⟩
    · simpa only [supp_prod, Values.support e he, family_support] using d
    · simp only [onExit_mk, supp_prod, Values.support e he, family_support]

theorem exhale_image (w : W) :
    exhaleSet P w = onExit e he '' exhaleSet (family e he P) w := by
  ext o
  constructor
  · rintro ⟨a, v, p, j, h, rfl⟩
    obtain ⟨b, rfl⟩ := e.surjective a
    refine ⟨_, ⟨b, v, p, j, h, rfl⟩, ?_⟩
    simp only [onExit_mk, Values.support e he, family_support]
  · rintro ⟨_, ⟨b, v, p, j, h, rfl⟩, rfl⟩
    exact ⟨e b, v, p, j, h, by simp only [onExit_mk, Values.support e he, family_support]⟩

theorem observe_image (w : W) :
    observeSet P w = onExit e he '' observeSet (family e he P) w := by
  ext o
  constructor
  · rintro ⟨a, v, p, j, h, rfl⟩
    obtain ⟨b, rfl⟩ := e.surjective a
    refine ⟨_, ⟨b, v, p, j, h, rfl⟩, ?_⟩
    simp only [onExit_mk, Values.support e he, family_support]
  · rintro ⟨_, ⟨b, v, p, j, h, rfl⟩, rfl⟩
    exact ⟨e b, v, p, j, h, by simp only [onExit_mk, Values.support e he, family_support]⟩

private theorem orFault_image {A B : Type} (f : A → B) (O : Set A) :
    orFault (f '' O) = (orFault O).map (fun U => f '' U) := by
  by_cases h : O = ∅ <;> simp [orFault, h]

variable {S T : Sig} {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} (V : Values F I J)

private theorem matched (hm : J.M.Equivariant) (a : I.sig.Act) (b : J.sig.Act)
    (d : J.sig.R b ≃ I.sig.R a) (hd : ∀ (π : FinPerm 𝔸) x, d (π • x) = π • d x)
    (hs : ∀ w, I.M.step a w = (J.M.step b w).map (fun O => onExit d hd '' O)) :
    Preserves J.M I.M (Tree.op a) (recode d (Tree.op b)) := by
  intro w hf
  have hn := mt faults_op_iff.mpr hf
  rw [hs] at hn
  cases hb : J.M.step b w with
  | none => simp [hb] at hn
  | some O =>
    apply (out_iff hf).mpr
    rw [recode_faults d _ hd hm, recode_diverges d _ hd hm]
    refine ⟨by simp [faults_op_iff, hb], fun o => ?_, iff_of_false not_diverges_op not_diverges_op⟩
    change _ ↔ o ∈ {z | J.M.ExitsTo (recode d (Tree.op b)) w z}
    rw [exits_image d _ hd]
    simp [exitsTo_op_iff, hs, hb]

theorem ghost_preserves (hm : J.M.Equivariant) (k : GKind S.Ty) (p : GKind.Arg 𝔸 I.ty W k) :
    Preserves J.M I.M (Tree.op (⟨.inr k, p⟩ : I.sig.Act)) (V.ghostCode k p) := by
  cases k with
  | inhale A =>
    apply matched hm ⟨.inr (.inhale A), p⟩ ⟨.inr (.inhale (F.ty A)), V.fam A p⟩
      (V.ty A) (V.ty_smul A)
    intro w
    exact congrArg some (inhale_image (V.ty A) (V.ty_smul A) p w)
  | exhale A =>
    apply matched hm ⟨.inr (.exhale A), p⟩ ⟨.inr (.exhale (F.ty A)), V.fam A p⟩
      (V.ty A) (V.ty_smul A)
    intro w
    exact (congrArg orFault (exhale_image (V.ty A) (V.ty_smul A) p w)).trans (orFault_image _ _)
  | observe A =>
    apply matched hm ⟨.inr (.observe A), p⟩ ⟨.inr (.observe (F.ty A)), V.fam A p⟩
      (V.ty A) (V.ty_smul A)
    intro w
    exact (congrArg orFault (observe_image (V.ty A) (V.ty_smul A) p w)).trans (orFault_image _ _)
  | new =>
    intro w hf
    apply (out_iff hf).mpr
    change ¬ J.M.Faults (Tree.op _) w ∧ _
    refine ⟨fun t => Option.some_ne_none _ (faults_op_iff.mp t), fun o => ?_,
      iff_of_false not_diverges_op not_diverges_op⟩
    exact exitsTo_op_iff.trans (exitsTo_op_iff (M := J.M) (a := ⟨.inr .new, ()⟩) (o := o)).symm

theorem ghost_smul (k : GKind S.Ty) (p : GKind.Arg 𝔸 I.ty W k) (π : FinPerm 𝔸) :
    V.ghostCode k (π • p) = π • V.ghostCode k p := by
  cases k with
  | inhale A =>
    exact (congrArg (fun Q => recode (V.ty A) (J.inhale (F.ty A) Q))
      (family_smul _ (V.ty_smul A) π p)).trans
      ((congrArg _ (J.smul_inhale π _ _).symm).trans (recode_smul _ _ (V.ty_smul A) π))
  | exhale A =>
    exact (congrArg (fun Q => recode (V.ty A) (J.exhale (F.ty A) Q))
      (family_smul _ (V.ty_smul A) π p)).trans
      ((congrArg _ (J.smul_exhale π _ _).symm).trans (recode_smul _ _ (V.ty_smul A) π))
  | observe A =>
    exact (congrArg (fun Q => recode (V.ty A) (J.observe (F.ty A) Q))
      (family_smul _ (V.ty_smul A) π p)).trans
      ((congrArg _ (J.smul_observe π _ _).symm).trans (recode_smul _ _ (V.ty_smul A) π))
  | new => exact (J.smul_new π).symm

end SSA.Ref.DataImplementation.Proofs
