module

public import Silmaril.SSA.Krishnaswami.Complete.TermModel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/TermModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

open Tm

namespace Syn

theorem proof_K_reidx_comp {Δ'' Δ' Δ A : Syn S} (u' : Δ'' ⟶ Δ') (u : Δ' ⟶ Δ) (f : KHom S Δ A) :
    reidx (u' ≫ u) f = reidx u' (reidx u f) := by
  induction u' using ind with | h u' => ?_
  induction u using ind with | h u => ?_
  induction f using kind with | h f => ?_
  simp only [synmk, tmnorm]

theorem proof_K_pure_bind {Δ A B : Syn S} (v : Δ ⟶ A) (g : KHom S (Δ ⊗ A) B) :
    bind (pureK v) g = reidx (lift (𝟙 Δ) v) g := by
  induction v using ind with | h v => ?_
  induction g using kind with | h g => ?_
  simp only [synmk]
  exact kmk_eq_kmk.2 (Eqv.bindT_pure_left v g)

theorem proof_K_bind_pure {Δ A : Syn S} (f : KHom S Δ A) : bind f (pureK (snd Δ A)) = f := by
  induction f using kind with | h f => ?_
  simp only [synmk]
  refine kmk_eq_kmk.2 ?_
  simpa only [tmnorm] using Eqv.bindT_pure_right f

theorem proof_K_bind_assoc {Δ A B C : Syn S} (f : KHom S Δ A) (g : KHom S (Δ ⊗ A) B) (h : KHom S (Δ ⊗ B) C) :
    bind (bind f g) h = bind f (bind g (reidx (fst Δ A ▷ B) h)) := by
  induction f using kind with | h f => ?_
  induction g using kind with | h g => ?_
  induction h using kind with | h h => ?_
  simp only [synmk]
  refine kmk_eq_kmk.2 ?_
  simpa only [tmnorm] using Eqv.bindT_assoc f g h

theorem proof_K_reidx_bind {Δ' Δ A B : Syn S} (u : Δ' ⟶ Δ) (f : KHom S Δ A) (g : KHom S (Δ ⊗ A) B) :
    reidx u (bind f g) = bind (reidx u f) (reidx (u ▷ A) g) := by
  induction u using ind with | h u => ?_
  induction f using kind with | h f => ?_
  induction g using kind with | h g => ?_
  simp only [synmk]
  exact kmk_eq_kmk.2 (Eqv.bindT_inst u f g)

theorem proof_K_inl_case {Δ A B C : Syn S} (g₁ : KHom S (Δ ⊗ A) C) (g₂ : KHom S (Δ ⊗ B) C) :
    reidx (Δ ◁ Distributive.inl A B) (caseK g₁ g₂) = g₁ := by
  induction g₁ using kind with | h g₁ => ?_
  induction g₂ using kind with | h g₂ => ?_
  simp only [synmk]
  refine kmk_eq_kmk.2 ?_
  simpa only [tmnorm] using Eqv.caseT_inl g₁ g₂

theorem proof_K_inr_case {Δ A B C : Syn S} (g₁ : KHom S (Δ ⊗ A) C) (g₂ : KHom S (Δ ⊗ B) C) :
    reidx (Δ ◁ Distributive.inr A B) (caseK g₁ g₂) = g₂ := by
  induction g₁ using kind with | h g₁ => ?_
  induction g₂ using kind with | h g₂ => ?_
  simp only [synmk]
  refine kmk_eq_kmk.2 ?_
  simpa only [tmnorm] using Eqv.caseT_inr g₁ g₂

theorem proof_K_case_ext {Δ A B C : Syn S} {g g' : KHom S (Δ ⊗ (A ⊕ₒ B)) C}
    (hl : reidx (Δ ◁ Distributive.inl A B) g = reidx (Δ ◁ Distributive.inl A B) g')
    (hr : reidx (Δ ◁ Distributive.inr A B) g = reidx (Δ ◁ Distributive.inr A B) g') : g = g' := by
  induction g using kind with | h g => ?_
  induction g' using kind with | h g' => ?_
  simp only [synmk, kmk_eq_kmk] at hl hr
  simp only [tmnorm] at hl hr
  exact kmk_eq_kmk.2 (Eqv.caseT_ext hl hr)

theorem proof_K_reidx_iter {Δ' Δ A B : Syn S} (u : Δ' ⟶ Δ) (g : KHom S (Δ ⊗ A) (B ⊕ₒ A)) :
    reidx (u ▷ A) (iterK g) = iterK (reidx (u ▷ A) g) := by
  induction u using ind with | h u => ?_
  induction g using kind with | h g => ?_
  simp only [synmk]
  exact kmk_eq_kmk.2 (Eqv.iterT_inst u g)

theorem proof_K_iter_fix {Δ A B : Syn S} (g : KHom S (Δ ⊗ A) (B ⊕ₒ A)) :
    iterK g = bind g (caseK (pureK (snd (Δ ⊗ A) B)) (reidx (fst Δ A ▷ A) (iterK g))) := by
  induction g using kind with | h g => ?_
  simp only [synmk]
  refine kmk_eq_kmk.2 ?_
  simpa only [tmnorm] using Eqv.iterT_fix g

theorem proof_K_iter_bind {Δ A B C : Syn S} (g : KHom S (Δ ⊗ A) (B ⊕ₒ A)) (h : KHom S (Δ ⊗ B) C) :
    bind (iterK g) (reidx (fst Δ A ▷ B) h) =
      iterK (bind g (caseK
        (bind (reidx (fst Δ A ▷ B) h) (pureK (snd ((Δ ⊗ A) ⊗ B) C ≫ Distributive.inl C A)))
        (pureK (snd (Δ ⊗ A) A ≫ Distributive.inr C A)))) := by
  induction g using kind with | h g => ?_
  induction h using kind with | h h => ?_
  simp only [synmk]
  refine kmk_eq_kmk.2 ?_
  simpa only [tmnorm] using Eqv.iterT_bind g h

theorem proof_K_iter_codiag {Δ A B : Syn S} (g : KHom S (Δ ⊗ A) ((B ⊕ₒ A) ⊕ₒ A)) :
    iterK (iterK g) =
      iterK (bind g (pureK (Distributive.case (snd (Δ ⊗ A) (B ⊕ₒ A))
        (snd (Δ ⊗ A) A ≫ Distributive.inr B A)))) := by
  induction g using kind with | h g => ?_
  simp only [synmk]
  refine kmk_eq_kmk.2 ?_
  simpa only [tmnorm] using Eqv.iterT_codiag g

theorem proof_K_iter_unif {Δ A A' B : Syn S} (h : Δ ⊗ A ⟶ A') (g : KHom S (Δ ⊗ A) (B ⊕ₒ A))
    (g' : KHom S (Δ ⊗ A') (B ⊕ₒ A'))
    (hyp : bind g (caseK (pureK (snd (Δ ⊗ A) B ≫ Distributive.inl B A'))
        (pureK (fst Δ A ▷ A ≫ h ≫ Distributive.inr B A'))) = reidx (lift (fst Δ A) h) g') :
    iterK g = reidx (lift (fst Δ A) h) (iterK g') := by
  induction h using ind with | h h => ?_
  induction g using kind with | h g => ?_
  induction g' using kind with | h g' => ?_
  simp only [synmk, kmk_eq_kmk] at hyp ⊢
  simp only [tmnorm] at hyp
  exact Eqv.iterT_unif h g g' hyp

end Syn

end SSA
