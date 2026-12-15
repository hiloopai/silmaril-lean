module

public import Silmaril.SSA.Krishnaswami.Cat.FreydToIndexed.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Cat.FreydToIndexed.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/FreydToIndexed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Freyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (F : Freyd.{w} V)

section Ops

variable {Δ Δ' Δ'' Γ A B C D : V}

/-- The action is sequencing: `Δ ⋉ f` runs `f` on the second component and returns the
context with the result. -/
theorem act_eq_bind (Δ : V) (f : F.Hom A B) :
    F.act Δ f = F.bind (F.reidx (snd Δ A) f) (F.J (fst Δ A ▷ B)) :=
  proof_act_eq_bind F Δ f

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

/-- (F5): iteration commutes with reindexing of the context. -/
theorem reidx_iter (u : Δ' ⟶ Δ) (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    F.reidx (u ▷ A) (F.iter g) = F.iter (F.reidx (u ▷ A) g) :=
  proof_reidx_iter F u g

/-- Lemma 1.5 of proofs.md: iteration remembers its context,
`g̃† = bind g‡ ⌈π₁ ▷ B⌉`. -/
theorem dagger_tilde (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    F.dagger (F.tilde g) = F.bind (F.iter g) (F.J (fst Δ A ▷ B)) :=
  proof_dagger_tilde F g

/-- (E2), naturality. -/
theorem iter_bind (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) (h : F.Hom (Δ ⊗ B) C) :
    F.bind (F.iter g) (F.reidx (fst Δ A ▷ B) h) =
      F.iter (F.bind g (F.case
        (F.bind (F.reidx (fst Δ A ▷ B) h) (F.J (snd ((Δ ⊗ A) ⊗ B) C ≫ inl C A)))
        (F.J (snd (Δ ⊗ A) A ≫ inr C A)))) :=
  proof_iter_bind F g h

/-- (E3), codiagonal. -/
theorem iter_codiag (g : F.Hom (Δ ⊗ A) ((B ⊕ₒ A) ⊕ₒ A)) :
    F.iter (F.iter g) =
      F.iter (F.bind g (F.J (case (snd (Δ ⊗ A) (B ⊕ₒ A)) (snd (Δ ⊗ A) A ≫ inr B A)))) :=
  proof_iter_codiag F g

/-- (E4), uniformity. -/
theorem iter_unif (h : Δ ⊗ A ⟶ A') (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) (g' : F.Hom (Δ ⊗ A') (B ⊕ₒ A'))
    (hyp : F.bind g (F.case (F.J (snd (Δ ⊗ A) B ≫ inl B A'))
      (F.J (fst Δ A ▷ A ≫ h ≫ inr B A'))) = F.reidx (lift (fst Δ A) h) g') :
    F.iter g = F.reidx (lift (fst Δ A) h) (F.iter g') :=
  proof_iter_unif F h g g' hyp

/-- The indexed Elgot Freyd category of a Freyd category with Elgot iteration (proofs.md §1.6):
the indexed Freyd category `F.toFreyd.toIndexed`, with `iter g = ĝ†`. -/
def toIndexed : IndexedElgotFreyd.{w} V :=
  F.toFreyd.toIndexed.withIter
    { iter := fun g => F.iter g
      reidx_iter := fun u g => F.reidx_iter u g
      iter_fix := fun g => F.iter_fix g
      iter_bind := fun g h => F.iter_bind g h
      iter_codiag := fun g => F.iter_codiag g
      iter_unif := fun h g g' hyp => F.iter_unif h g g' hyp }

/-- The indexed Freyd category underlying `F.toIndexed` is that of the underlying Freyd
category. -/
theorem toIndexed_toIndexedFreyd : F.toIndexed.toIndexedFreyd = F.toFreyd.toIndexed := rfl

@[simp] theorem toIndexed_Hom (Δ A : V) : F.toIndexed.Hom Δ A = F.Hom Δ A := rfl

theorem toIndexed_reidx (u : Δ' ⟶ Δ) (f : F.Hom Δ A) :
    F.toIndexed.reidx u f = F.comp (F.J u) f := rfl

theorem toIndexed_pure (v : Δ ⟶ A) : F.toIndexed.pure v = F.J v := rfl

theorem toIndexed_bind (f : F.Hom Δ A) (g : F.Hom (Δ ⊗ A) B) :
    F.toIndexed.bind f g = F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ f) g) := rfl

theorem toIndexed_case (g₁ : F.Hom (Δ ⊗ A) C) (g₂ : F.Hom (Δ ⊗ B) C) :
    F.toIndexed.case g₁ g₂ = F.comp (F.J (distl Δ A B)) (F.copair g₁ g₂) := rfl

theorem toIndexed_abort :
    (F.toIndexed.abort : F.toIndexed.Hom (Δ ⊗ 𝟘_ V) C) = F.J Distributive.abort := rfl

/-- `iter g = ĝ†`, with `ĝ` written with the operations of `F.toFreyd.toIndexed`. -/
theorem toIndexed_iter (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    F.toIndexed.iter g =
      F.dagger (F.toFreyd.toIndexed.bind g (F.toFreyd.toIndexed.pure
        (case (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A)) (fst Δ A ▷ A ≫ inr B (Δ ⊗ A))))) := rfl

/-- `iter g = ĝ†`. -/
theorem toIndexed_iter_eq (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    F.toIndexed.iter g = F.dagger (F.hat g) := rfl

end ElgotFreyd

end SSA
