module

public import Silmaril.SSA.Krishnaswami.Cat.FreydToIndexed.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/FreydToIndexed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Freyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (F : Freyd.{w} V)

section Ops

variable {Δ Δ' Δ'' Γ A B C D : V}

theorem proof_act_eq_bind (Δ : V) (f : F.Hom A B) :
    F.act Δ f = F.bind (F.reidx (snd Δ A) f) (F.J (fst Δ A ▷ B)) := by
  have e : lift (𝟙 (Δ ⊗ A)) (𝟙 (Δ ⊗ A)) ≫ (Δ ⊗ A) ◁ snd Δ A ≫ fst Δ A ▷ A = 𝟙 _ := by
    ext <;> simp
  change _ = F.comp (F.J _) (F.comp (F.act (Δ ⊗ A) (F.comp (F.J (snd Δ A)) f))
    (F.J (fst Δ A ▷ B)))
  rw [F.act_comp, F.act_J, F.assoc, ← F.act_natural, F.J_comp_comp, F.J_comp_comp,
    Category.assoc, e, F.id_comp]

end Ops

end Freyd

namespace ElgotFreyd

open Distributive

-- Context maps stay in the forms `u ▷ A` and `Γ ◁ f`; see `whiskerRight_comp_whiskerRight`.
attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc
  MonoidalCategory.tensor_whiskerLeft

attribute [local simp] whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc
  whisker_exchange_assoc tensorHom_def lift_fst_comp_snd lift_fst_snd_comp

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (F : ElgotFreyd.{w} V) {Δ Δ' A A' B C : V}

/-- Proves an equation between two maps out of `Γ ⊗ (A ⊕ₒ B)` by the universal property of the
coproduct in the context `Γ`, simplifying each of the two components. -/
local macro "case_simp" : tactic =>
  `(tactic| (apply case_ext <;>
    simp [comp_lift, comp_lift_assoc, distl, lift_comp_inl_case, lift_comp_inr_case]))

theorem proof_reidx_iter (u : Δ' ⟶ Δ) (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    F.reidx (u ▷ A) (F.iter g) = F.iter (F.reidx (u ▷ A) g) := by
  symm
  refine F.uniformity _ _ (u ▷ A) ?_
  rw [hat_J, F.J_comp_eq_reidx, hat, F.reidx_bind, F.reidx_J]
  congr 2
  case_simp

theorem proof_dagger_tilde (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    F.dagger (F.tilde g) = F.bind (F.iter g) (F.J (fst Δ A ▷ B)) := by
  -- `Φ = (Δ ⋉ ĝ) ; J δ`, and `d = ⟨π₁, id⟩`
  have key : F.comp (F.tilde g) (F.J (desc (inl (Δ ⊗ B) (Δ ⊗ (Δ ⊗ A)))
      (lift (fst Δ A) (𝟙 (Δ ⊗ A)) ≫ inr (Δ ⊗ B) (Δ ⊗ (Δ ⊗ A))))) =
      F.comp (F.J (lift (fst Δ A) (𝟙 (Δ ⊗ A))))
        (F.comp (F.act Δ (F.hat g)) (F.J (distl Δ B (Δ ⊗ A)))) := by
    rw [F.proof_act_eq_bind, tilde_J, F.bind_comp, ← F.J_comp, F.J_comp_eq_reidx, F.reidx_bind,
      F.reidx_J, F.reidx_reidx, lift_snd, F.reidx_id, hat, F.bind_assoc,
      F.reidx_J, F.J_bind, F.reidx_J]
    congr 2
    case_simp
  rw [F.uniformity _ _ _ key, ← F.strength, F.proof_act_eq_bind, F.J_comp_eq_reidx, F.reidx_bind,
    F.reidx_J, F.reidx_reidx, lift_snd, F.reidx_id]
  congr 2
  simp

theorem proof_iter_bind (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) (h : F.Hom (Δ ⊗ B) C) :
    F.bind (F.iter g) (F.reidx (fst Δ A ▷ B) h) =
      F.iter (F.bind g (F.case
        (F.bind (F.reidx (fst Δ A ▷ B) h) (F.J (snd ((Δ ⊗ A) ⊗ B) C ≫ inl C A)))
        (F.J (snd (Δ ⊗ A) A ≫ inr C A)))) := by
  have h₁ : F.bind (F.iter g) (F.reidx (fst Δ A ▷ B) h) = F.comp (F.dagger (F.tilde g)) h := by
    rw [F.proof_dagger_tilde, F.bind_comp, F.J_comp_eq_reidx]
  rw [h₁, F.naturality, tilde_comp, F.reidx_inl_copair, F.reidx_inr_copair]
  refine congrArg F.dagger ?_
  rw [hat, F.bind_assoc, F.case_bind_wk, F.bind_assoc, F.J_bind, F.J_bind]
  congr 2
  · rw [F.comp_J, F.reidx_bind]
    congr 1
    simp [F.reidx_J]
  · simp [F.reidx_J]

theorem proof_iter_codiag (g : F.Hom (Δ ⊗ A) ((B ⊕ₒ A) ⊕ₒ A)) :
    F.iter (F.iter g) =
      F.iter (F.bind g (F.J (case (snd (Δ ⊗ A) (B ⊕ₒ A)) (snd (Δ ⊗ A) A ≫ inr B A)))) := by
  -- `q = δ ; (π₂ + id)`, and `(g‡)^ = g̃† ; J q`
  have hq : fst Δ A ▷ (B ⊕ₒ A) ≫ case (snd Δ B ≫ inl B (Δ ⊗ A)) (inr B (Δ ⊗ A)) =
      case (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A)) (fst Δ A ▷ A ≫ inr B (Δ ⊗ A)) := by
    rw [whiskerRight_case, whiskerRight_snd_assoc]
  have h₁ : F.hat (F.iter g) = F.comp (F.dagger (F.tilde g))
      (F.J (case (snd Δ B ≫ inl B (Δ ⊗ A)) (inr B (Δ ⊗ A)))) := by
    rw [F.proof_dagger_tilde, F.bind_comp, ← F.J_comp, hq, hat]
  change F.dagger (F.hat (F.iter g)) = F.dagger (F.hat _)
  rw [h₁, F.naturality, ← F.codiagonal]
  refine congrArg F.dagger ?_
  rw [F.assoc, F.copair_comp, tilde_comp, F.reidx_inl_copair, F.reidx_inr_copair, hat,
    F.bind_assoc, F.reidx_J, F.J_bind, F.reidx_J, ← F.J_comp, ← F.J_comp, ← F.J_comp,
    F.reidx_J, F.reidx_J, F.case_J]
  congr 2
  apply case_ext <;> simp [comp_lift_assoc, hq]

theorem proof_iter_unif (h : Δ ⊗ A ⟶ A') (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) (g' : F.Hom (Δ ⊗ A') (B ⊕ₒ A'))
    (hyp : F.bind g (F.case (F.J (snd (Δ ⊗ A) B ≫ inl B A'))
      (F.J (fst Δ A ▷ A ≫ h ≫ inr B A'))) = F.reidx (lift (fst Δ A) h) g') :
    F.iter g = F.reidx (lift (fst Δ A) h) (F.iter g') := by
  refine F.uniformity _ _ (lift (fst Δ A) h) ?_
  rw [hat_J, F.J_comp_eq_reidx, hat, F.reidx_bind, ← hyp, F.bind_assoc, F.case_J, F.J_bind,
    F.reidx_J, F.reidx_J, F.reidx_J]
  congr 2
  case_simp

end ElgotFreyd

end SSA
