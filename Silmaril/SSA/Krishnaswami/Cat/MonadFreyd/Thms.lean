module

public import Silmaril.SSA.Krishnaswami.Cat.MonadFreyd.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Cat.MonadFreyd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/MonadFreyd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace StrongMonad

open Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] (T : StrongMonad V)

variable [Distributive V]

section Indexed

variable {Δ Δ' A B C : V}

/-- Copairing in `T.toFreyd.toIndexed` is the copairing of `V` in the context `Δ`:
`J(δ) ; [g₁, g₂] = δ ; [g₁, g₂]`. -/
theorem toFreyd_toIndexed_case (g₁ : Δ ⊗ A ⟶ T.obj C) (g₂ : Δ ⊗ B ⟶ T.obj C) :
    T.toFreyd.toIndexed.case g₁ g₂ = Distributive.case g₁ g₂ :=
  proof_toFreyd_toIndexed_case T g₁ g₂

/-- The computation out of `Δ ⊗ 𝟘` in `T.toFreyd.toIndexed` is the map of `V`. -/
theorem toFreyd_toIndexed_abort :
    (T.toFreyd.toIndexed.abort : T.toFreyd.toIndexed.Hom (Δ ⊗ 𝟘_ V) C) = Distributive.abort :=
  Distributive.abort_ext _ _

end Indexed

/-- The indexed Freyd category of a strong monad on a distributive category (proofs.md §1.9):
computations of type `A` in context `Δ` are maps `Δ ⟶ T A`, reindexing is precomposition,
`pure v = v ≫ η`, `bind f g = ⟨id, f⟩ ≫ τ ≫ g*`, and copairing and `abort` are those of `V`.

It is the indexed Freyd category `T.toFreyd.toIndexed` of the Freyd category of `T`
(`toIndexedFreyd_eq`), with its operations replaced by these explicit ones; the laws (R),
(F1)–(F4) are those of `Freyd.toIndexed`. -/
def toIndexedFreyd : IndexedFreyd.{v} V :=
  T.toFreyd.toIndexed.copy
    (reidx' := fun {Δ' Δ A} (u : Δ' ⟶ Δ) (f : Δ ⟶ T.obj A) => u ≫ f)
    (h_reidx := by funext Δ' Δ A u f; exact (T.toFreyd_toIndexed_reidx u f).symm)
    (pure' := fun {Δ A} (v : Δ ⟶ A) => T.ret v)
    (h_pure := rfl)
    (bind' := fun {Δ A B} (f : Δ ⟶ T.obj A) (g : Δ ⊗ A ⟶ T.obj B) => T.bind f g)
    (h_bind := by funext Δ A B f g; exact (T.toFreyd_toIndexed_bind f g).symm)
    (case' := fun {Δ A B C} (g₁ : Δ ⊗ A ⟶ T.obj C) (g₂ : Δ ⊗ B ⟶ T.obj C) =>
      Distributive.case g₁ g₂)
    (h_case := by funext Δ A B C g₁ g₂; exact (T.toFreyd_toIndexed_case g₁ g₂).symm)
    (abort' := fun {Δ C} => (Distributive.abort : Δ ⊗ 𝟘_ V ⟶ T.obj C))

/-- The indexed Freyd category of a strong monad is the indexed Freyd category of its Freyd
category (proofs.md §1.9). -/
theorem toIndexedFreyd_eq : T.toIndexedFreyd = T.toFreyd.toIndexed :=
  IndexedFreyd.copy_eq ..

section Unfold

variable {Δ Δ' A B C : V}

@[simp] theorem toIndexedFreyd_Hom (Δ A : V) : T.toIndexedFreyd.Hom Δ A = (Δ ⟶ T.obj A) := rfl

theorem toIndexedFreyd_reidx (u : Δ' ⟶ Δ) (f : Δ ⟶ T.obj A) :
    T.toIndexedFreyd.reidx u f = u ≫ f := rfl

theorem toIndexedFreyd_pure (v : Δ ⟶ A) : T.toIndexedFreyd.pure v = v ≫ T.unit A := rfl

theorem toIndexedFreyd_bind (f : Δ ⟶ T.obj A) (g : Δ ⊗ A ⟶ T.obj B) :
    T.toIndexedFreyd.bind f g = lift (𝟙 Δ) f ≫ T.str Δ A ≫ T.ext g := rfl

theorem toIndexedFreyd_case (g₁ : Δ ⊗ A ⟶ T.obj C) (g₂ : Δ ⊗ B ⟶ T.obj C) :
    T.toIndexedFreyd.case g₁ g₂ = Distributive.case g₁ g₂ := rfl

theorem toIndexedFreyd_abort :
    (T.toIndexedFreyd.abort : T.toIndexedFreyd.Hom (Δ ⊗ 𝟘_ V) C) = Distributive.abort := rfl

end Unfold

end StrongMonad

namespace StrongElgotMonad

open Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (T : StrongElgotMonad V)

/-- The underlying Freyd category is that of the underlying strong monad. -/
theorem toElgotFreyd_toFreyd : T.toElgotFreyd.toFreyd = T.toStrongMonad.toFreyd := rfl

@[simp] theorem toElgotFreyd_Hom (A B : V) : T.toElgotFreyd.Hom A B = (A ⟶ T.obj B) :=
  proof_toElgotFreyd_Hom T A B

theorem toElgotFreyd_comp {A B C : V} (f : A ⟶ T.obj B) (g : B ⟶ T.obj C) :
    T.toElgotFreyd.comp f g = f ≫ T.ext g := rfl

theorem toElgotFreyd_J {A B : V} (v : A ⟶ B) : T.toElgotFreyd.J v = v ≫ T.unit B := rfl

theorem toElgotFreyd_act (Δ : V) {A B : V} (f : A ⟶ T.obj B) :
    T.toElgotFreyd.act Δ f = Δ ◁ f ≫ T.str Δ B := rfl

theorem toElgotFreyd_copair {A B C : V} (f : A ⟶ T.obj C) (g : B ⟶ T.obj C) :
    T.toElgotFreyd.copair f g = desc f g := rfl

theorem toElgotFreyd_dagger {A B : V} (f : A ⟶ T.obj (B ⊕ₒ A)) :
    T.toElgotFreyd.dagger f = T.dagger f := rfl

/-! ### The indexed Elgot Freyd category of a strong Elgot monad -/

section Indexed

variable {Δ Δ' A B C : V}

/-- The loop body `ĝ` of the Elgot Freyd category of `T` (`ElgotFreyd.hat`) is the loop body
`T.hat g` written with the strength. -/
theorem toElgotFreyd_hat (g : Δ ⊗ A ⟶ T.obj (B ⊕ₒ A)) : T.toElgotFreyd.hat g = T.hat g :=
  T.toStrongMonad.toFreyd_toIndexed_bind g _

/-- Iteration in `T.toElgotFreyd.toIndexed` is `ĝ†`, with `ĝ` written with the strength. -/
theorem toElgotFreyd_toIndexed_iter (g : Δ ⊗ A ⟶ T.obj (B ⊕ₒ A)) :
    T.toElgotFreyd.toIndexed.iter g = T.dagger (T.hat g) :=
  congrArg T.dagger (T.toElgotFreyd_hat g)

end Indexed

/-- The indexed Elgot Freyd category of a strong Elgot monad (proofs.md §1.9): computations of
type `A` in context `Δ` are maps `Δ ⟶ T A`, reindexing is precomposition, `pure v = v ≫ η`,
`bind f g = ⟨id, f⟩ ≫ τ ≫ g*`, copairing and `abort` are those of `V`, and `iter g = ĝ†`.

It is the indexed Elgot Freyd category `T.toElgotFreyd.toIndexed` of the Elgot Freyd category
of `T` (`toIndexedElgotFreyd_eq`), with its operations replaced by these explicit ones; the laws
(R), (F1)–(F5), (E1)–(E4) are those of `ElgotFreyd.toIndexed`. -/
def toIndexedElgotFreyd : IndexedElgotFreyd.{v} V :=
  T.toElgotFreyd.toIndexed.copy
    (reidx' := fun {Δ' Δ A} (u : Δ' ⟶ Δ) (f : Δ ⟶ T.obj A) => u ≫ f)
    (h_reidx := by funext Δ' Δ A u f; exact (T.toStrongMonad.toFreyd_toIndexed_reidx u f).symm)
    (pure' := fun {Δ A} (v : Δ ⟶ A) => T.ret v)
    (h_pure := rfl)
    (bind' := fun {Δ A B} (f : Δ ⟶ T.obj A) (g : Δ ⊗ A ⟶ T.obj B) => T.bind f g)
    (h_bind := by funext Δ A B f g; exact (T.toStrongMonad.toFreyd_toIndexed_bind f g).symm)
    (case' := fun {Δ A B C} (g₁ : Δ ⊗ A ⟶ T.obj C) (g₂ : Δ ⊗ B ⟶ T.obj C) =>
      Distributive.case g₁ g₂)
    (h_case := by
      funext Δ A B C g₁ g₂; exact (T.toStrongMonad.toFreyd_toIndexed_case g₁ g₂).symm)
    (abort' := fun {Δ C} => (Distributive.abort : Δ ⊗ 𝟘_ V ⟶ T.obj C))
    (iter' := fun {Δ A B} (g : Δ ⊗ A ⟶ T.obj (B ⊕ₒ A)) => T.dagger (T.hat g))
    (h_iter := by funext Δ A B g; exact (T.toElgotFreyd_toIndexed_iter g).symm)

/-- The indexed Elgot Freyd category of a strong Elgot monad is the indexed Elgot Freyd category
of its Elgot Freyd category (proofs.md §1.9). -/
theorem toIndexedElgotFreyd_eq : T.toIndexedElgotFreyd = T.toElgotFreyd.toIndexed :=
  IndexedElgotFreyd.copy_eq ..

/-- The underlying indexed Freyd category is that of the underlying strong monad. -/
theorem toIndexedElgotFreyd_toIndexedFreyd :
    T.toIndexedElgotFreyd.toIndexedFreyd = T.toStrongMonad.toIndexedFreyd := rfl

section Unfold

variable {Δ Δ' A B C : V}

@[simp] theorem toIndexedElgotFreyd_Hom (Δ A : V) : T.toIndexedElgotFreyd.Hom Δ A = (Δ ⟶ T.obj A) := rfl

theorem toIndexedElgotFreyd_reidx (u : Δ' ⟶ Δ) (f : Δ ⟶ T.obj A) : T.toIndexedElgotFreyd.reidx u f = u ≫ f := rfl

theorem toIndexedElgotFreyd_pure (v : Δ ⟶ A) : T.toIndexedElgotFreyd.pure v = v ≫ T.unit A := rfl

theorem toIndexedElgotFreyd_bind (f : Δ ⟶ T.obj A) (g : Δ ⊗ A ⟶ T.obj B) :
    T.toIndexedElgotFreyd.bind f g = lift (𝟙 Δ) f ≫ T.str Δ A ≫ T.ext g := rfl

theorem toIndexedElgotFreyd_case (g₁ : Δ ⊗ A ⟶ T.obj C) (g₂ : Δ ⊗ B ⟶ T.obj C) :
    T.toIndexedElgotFreyd.case g₁ g₂ = Distributive.case g₁ g₂ := rfl

theorem toIndexedElgotFreyd_abort : (T.toIndexedElgotFreyd.abort : T.toIndexedElgotFreyd.Hom (Δ ⊗ 𝟘_ V) C) = Distributive.abort :=
  rfl

theorem toIndexedElgotFreyd_iter (g : Δ ⊗ A ⟶ T.obj (B ⊕ₒ A)) :
    T.toIndexedElgotFreyd.iter g = T.dagger (T.hat g) := rfl

/-- The loop body `ĝ` is the one of notes §1.4, `ĝ = ⟨π₁, g⟩ ; τ ; T(δ ; (π₂ + id))`: thread the
parameter through the loop with the strength at `Δ`, then distribute.  (proofs.md §1.9: "this
`ĝ` is the `ĝ` of notes §1.4".) -/
theorem hat_eq (g : Δ ⊗ A ⟶ T.obj (B ⊕ₒ A)) :
    T.hat g = lift (fst Δ A) g ≫ T.str Δ (B ⊕ₒ A) ≫
      T.map (distl Δ B A ≫ desc (snd Δ B ≫ inl B (Δ ⊗ A)) (inr B (Δ ⊗ A))) :=
  proof_hat_eq T g

end Unfold

end StrongElgotMonad

end SSA
