module

public import Silmaril.SSA.Krishnaswami.Cat.Freyd.Thms
public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Cat.FreydToIndexed.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/FreydToIndexed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Freyd categories are indexed Freyd categories (proofs.md §1.4–§1.6)

* `Freyd.toIndexed`: a Freyd category `F` over a distributive category `V` gives an indexed Freyd
  category with the same computations, with
  `reidx u f = J u ; f`, `pure v = J v`, `bind f g = J ⟨id, id⟩ ; (Δ ⋉ f) ; g`,
  `case g₁ g₂ = J δ ; [g₁, g₂]` and `abort = J ¡`.  The laws (R), (F1)–(F4) of proofs.md §1.1
  are proved from the laws of the action.
* `ElgotFreyd.toIndexed`: with Elgot iteration, `iter g = ĝ†` where
  `ĝ = bind g ⌈case (π₂ ; inl) (π₁ ▷ A ; inr)⌉` is the loop body that carries the context
  along.  The laws (F5), (E1)–(E4) are proved as in proofs.md §1.5–§1.6.  It is the usual
  argument for a strong Elgot monad, with the action in place of the strength; the case of a
  monad is a corollary (`SSA/Cat/MonadFreyd.lean`).

The first part of the file is a small calculus for a Freyd category (pure maps compose, the
second projection is natural for the action).  After the construction of `Freyd.toIndexed`, the
proofs use the laws of an indexed Freyd category and the derived lemmas of
`SSA/Cat/IndexedFreyd.lean`, restated for operations `Freyd.reidx`, `Freyd.bind`, `Freyd.case`
that are those of `F.toIndexed` typed in `F`, and a few lemmas that relate the composition, the
copairing and the action of `F` to them (`Freyd.comp_eq_bind`, `Freyd.bind_comp`,
`Freyd.case_comp`, `Freyd.act_eq_bind`, …).

Where the axioms of the action are used: `act_unit` only in `Freyd.act_comp_J_snd` (hence in the
right unit law (F1), in `Freyd.comp_eq_bind` and, through `Freyd.comp_J`, in (E2)); `act_assoc`
only in (F2), `Freyd.toIndexed_bind_assoc`; `strength` only in `ElgotFreyd.dagger_tilde` (hence
in (E2) and (E3)).
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ## One lemma about indexed Freyd categories -/

namespace IndexedFreyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (K : IndexedFreyd.{w} V)

/-- Reindexing along a pure copairing is the copairing of the reindexings. -/
theorem reidx_case_pure {Δ A B C D : V} (a : Δ ⊗ A ⟶ C) (b : Δ ⊗ B ⟶ C) (k : K.Hom C D) :
    K.reidx (Distributive.case a b) k = K.case (K.reidx a k) (K.reidx b k) := by
  apply K.case_ext
  · rw [reidx_reidx, Distributive.inl_case, K.inl_case]
  · rw [reidx_reidx, Distributive.inr_case, K.inr_case]

end IndexedFreyd

/-! ## A calculus for Freyd categories -/

namespace Freyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (F : Freyd.{w} V)

/-- Two pure maps in front of a computation compose. -/
theorem J_comp_comp {A B C D : V} (u : A ⟶ B) (v : B ⟶ C) (f : F.Hom C D) :
    F.comp (F.J u) (F.comp (F.J v) f) = F.comp (F.J (u ≫ v)) f :=
  proof_J_comp_comp F u v f

/-- `act_natural`, followed by a computation. -/
theorem act_natural_assoc {Δ' Δ A B C : V} (u : Δ' ⟶ Δ) (f : F.Hom A B) (k : F.Hom (Δ ⊗ B) C) :
    F.comp (F.J (u ▷ A)) (F.comp (F.act Δ f) k) =
      F.comp (F.act Δ' f) (F.comp (F.J (u ▷ B)) k) :=
  proof_act_natural_assoc F u f k

/-- `act_assoc`, followed by a computation. -/
theorem act_assoc_assoc (Δ Δ' : V) {A B C : V} (f : F.Hom A B) (k : F.Hom (Δ ⊗ Δ' ⊗ B) C) :
    F.comp (F.act (Δ ⊗ Δ') f) (F.comp (F.J (α_ Δ Δ' B).hom) k) =
      F.comp (F.J (α_ Δ Δ' A).hom) (F.comp (F.act Δ (F.act Δ' f)) k) :=
  proof_act_assoc_assoc F Δ Δ' f k

/-- The second projection is natural for the action: `(Δ ⋉ f) ; J π₂ = J π₂ ; f`.  This is
`act_unit` transported along `! : Δ ⟶ 𝟙` by `act_natural`. -/
theorem act_comp_J_snd (Δ : V) {A B : V} (f : F.Hom A B) :
    F.comp (F.act Δ f) (F.J (snd Δ B)) = F.comp (F.J (snd Δ A)) f :=
  proof_act_comp_J_snd F Δ f

/-- `act_comp_J_snd`, followed by a computation. -/
theorem act_comp_J_snd_assoc (Δ : V) {A B C : V} (f : F.Hom A B) (k : F.Hom B C) :
    F.comp (F.act Δ f) (F.comp (F.J (snd Δ B)) k) = F.comp (F.J (snd Δ A)) (F.comp f k) := by
  rw [← F.assoc, F.act_comp_J_snd, F.assoc]

/-- Copairing is natural in the target. -/
theorem copair_comp {A B C D : V} (f : F.Hom A C) (g : F.Hom B C) (k : F.Hom C D) :
    F.comp (F.copair f g) k = F.copair (F.comp f k) (F.comp g k) := by
  apply F.copair_ext
  · rw [← F.assoc, F.inl_copair, F.inl_copair]
  · rw [← F.assoc, F.inr_copair, F.inr_copair]

/-! ### The laws of an indexed Freyd category -/

/-- (F1), left unit. -/
theorem toIndexed_pure_bind {Δ A B : V} (v : Δ ⟶ A) (g : F.Hom (Δ ⊗ A) B) :
    F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ (F.J v)) g) =
      F.comp (F.J (lift (𝟙 Δ) v)) g := by
  rw [F.act_J, F.J_comp_comp, lift_whiskerLeft, Category.id_comp]

/-- (F1), right unit. -/
theorem toIndexed_bind_pure {Δ A : V} (f : F.Hom Δ A) :
    F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ f) (F.J (snd Δ A))) = f := by
  rw [F.act_comp_J_snd, F.J_comp_comp, lift_snd, F.id_comp]

/-- (F3): sequencing commutes with reindexing. -/
theorem toIndexed_reidx_bind {Δ' Δ A B : V} (u : Δ' ⟶ Δ) (f : F.Hom Δ A)
    (g : F.Hom (Δ ⊗ A) B) :
    F.comp (F.J u) (F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ f) g)) =
      F.comp (F.J (lift (𝟙 Δ') (𝟙 Δ')))
        (F.comp (F.act Δ' (F.comp (F.J u) f)) (F.comp (F.J (u ▷ A)) g)) := by
  have e : lift (𝟙 Δ') (𝟙 Δ') ≫ Δ' ◁ u ≫ u ▷ Δ = u ≫ lift (𝟙 Δ) (𝟙 Δ) := by ext <;> simp
  rw [F.act_comp, F.act_J, F.assoc, ← F.act_natural_assoc, F.J_comp_comp,
    F.J_comp_comp, F.J_comp_comp, Category.assoc, e]

/-- (F2): sequencing is associative. -/
theorem toIndexed_bind_assoc {Δ A B C : V} (f : F.Hom Δ A) (g : F.Hom (Δ ⊗ A) B)
    (h : F.Hom (Δ ⊗ B) C) :
    F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ)))
        (F.comp (F.act Δ (F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ f) g))) h) =
      F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ f)
        (F.comp (F.J (lift (𝟙 (Δ ⊗ A)) (𝟙 (Δ ⊗ A))))
          (F.comp (F.act (Δ ⊗ A) g) (F.comp (F.J (fst Δ A ▷ B)) h)))) :=
  proof_toIndexed_bind_assoc F f g h

/-- (F4), uniqueness: `J (Δ ◁ inl)` and `J (Δ ◁ inr)` are jointly epic. -/
theorem toIndexed_case_ext {Δ A B C : V} {g g' : F.Hom (Δ ⊗ (A ⊕ₒ B)) C}
    (hl : F.comp (F.J (Δ ◁ Distributive.inl A B)) g = F.comp (F.J (Δ ◁ Distributive.inl A B)) g')
    (hr : F.comp (F.J (Δ ◁ Distributive.inr A B)) g =
      F.comp (F.J (Δ ◁ Distributive.inr A B)) g') : g = g' :=
  proof_toIndexed_case_ext F hl hr

/-- (F4): `Δ ⊗ 𝟘` is initial for computations. -/
theorem toIndexed_abort_ext {Δ C : V} (g g' : F.Hom (Δ ⊗ 𝟘_ V) C) : g = g' :=
  proof_toIndexed_abort_ext F g g'

/-- The indexed Freyd category of a Freyd category (proofs.md §1.4): the computations of type
`A` in context `Δ` are the maps `Δ → A` of `K`; reindexing is precomposition with a pure map;
sequencing duplicates the context and runs the first computation beside one copy. -/
def toIndexed : IndexedFreyd.{w} V where
  Hom Δ A := F.Hom Δ A
  reidx u f := F.comp (F.J u) f
  pure v := F.J v
  bind {Δ _ _} f g := F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ f) g)
  case {Δ A B _} g₁ g₂ := F.comp (F.J (Distributive.distl Δ A B)) (F.copair g₁ g₂)
  abort := F.J Distributive.abort
  reidx_id f := F.id_comp f
  reidx_comp u' u f := (F.J_comp_comp u' u f).symm
  reidx_pure u v := (F.J_comp u v).symm
  pure_bind v g := F.toIndexed_pure_bind v g
  bind_pure f := F.toIndexed_bind_pure f
  bind_assoc f g h := F.toIndexed_bind_assoc f g h
  reidx_bind u f g := F.toIndexed_reidx_bind u f g
  inl_case g₁ g₂ := by
    rw [F.J_comp_comp, Distributive.whiskerLeft_inl_distl, F.inl_copair]
  inr_case g₁ g₂ := by
    rw [F.J_comp_comp, Distributive.whiskerLeft_inr_distl, F.inr_copair]
  case_ext hl hr := F.toIndexed_case_ext hl hr
  abort_ext g g' := F.toIndexed_abort_ext g g'

section Unfold

variable {Δ Δ' A B C : V}

@[simp] theorem toIndexed_Hom (Δ A : V) : F.toIndexed.Hom Δ A = F.Hom Δ A := rfl

theorem toIndexed_reidx (u : Δ' ⟶ Δ) (f : F.Hom Δ A) :
    F.toIndexed.reidx u f = F.comp (F.J u) f := rfl

theorem toIndexed_pure (v : Δ ⟶ A) : F.toIndexed.pure v = F.J v := rfl

theorem toIndexed_bind (f : F.Hom Δ A) (g : F.Hom (Δ ⊗ A) B) :
    F.toIndexed.bind f g = F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ f) g) := rfl

theorem toIndexed_case (g₁ : F.Hom (Δ ⊗ A) C) (g₂ : F.Hom (Δ ⊗ B) C) :
    F.toIndexed.case g₁ g₂ = F.comp (F.J (Distributive.distl Δ A B)) (F.copair g₁ g₂) := rfl

theorem toIndexed_abort :
    (F.toIndexed.abort : F.toIndexed.Hom (Δ ⊗ 𝟘_ V) C) = F.J Distributive.abort := rfl

end Unfold

/-! ### The operations of `F.toIndexed` as operations on the computations of `F`

`F.toIndexed.Hom Δ A` is `F.Hom Δ A` only up to unfolding `toIndexed`, and `rw` does not see
through that.  The iteration laws are therefore proved for the operations `F.reidx`, `F.bind`
and `F.case` below, which are those of `F.toIndexed` with their types stated in `F`; pure
computations are written `F.J v`.  The laws of an indexed Freyd category and the derived
lemmas of `SSA/Cat/IndexedFreyd.lean` are restated for them; each is the corresponding fact
about `F.toIndexed`. -/

section Ops

variable {Δ Δ' Δ'' Γ A B C D : V}

/-- Reindexing, `J u ; f`: `F.toIndexed.reidx`. -/
def reidx (u : Δ' ⟶ Δ) (f : F.Hom Δ A) : F.Hom Δ' A := F.toIndexed.reidx u f

/-- Sequencing, `J ⟨id, id⟩ ; (Δ ⋉ f) ; g`: `F.toIndexed.bind`. -/
def bind (f : F.Hom Δ A) (g : F.Hom (Δ ⊗ A) B) : F.Hom Δ B := F.toIndexed.bind f g

/-- Copairing in a context, `J δ ; [g₁, g₂]`: `F.toIndexed.case`. -/
def case (g₁ : F.Hom (Δ ⊗ A) C) (g₂ : F.Hom (Δ ⊗ B) C) : F.Hom (Δ ⊗ (A ⊕ₒ B)) C :=
  F.toIndexed.case g₁ g₂

theorem toIndexed_reidx_eq (u : Δ' ⟶ Δ) (f : F.Hom Δ A) :
    F.toIndexed.reidx u f = F.reidx u f := rfl

theorem toIndexed_bind_eq (f : F.Hom Δ A) (g : F.Hom (Δ ⊗ A) B) :
    F.toIndexed.bind f g = F.bind f g := rfl

theorem toIndexed_case_eq (g₁ : F.Hom (Δ ⊗ A) C) (g₂ : F.Hom (Δ ⊗ B) C) :
    F.toIndexed.case g₁ g₂ = F.case g₁ g₂ := rfl

/-- Precomposition with a pure map is reindexing. -/
theorem J_comp_eq_reidx (u : Δ' ⟶ Δ) (f : F.Hom Δ A) : F.comp (F.J u) f = F.reidx u f := rfl

theorem reidx_id (f : F.Hom Δ A) : F.reidx (𝟙 Δ) f = f := F.toIndexed.reidx_id f

theorem reidx_reidx (u' : Δ'' ⟶ Δ') (u : Δ' ⟶ Δ) (f : F.Hom Δ A) :
    F.reidx u' (F.reidx u f) = F.reidx (u' ≫ u) f := F.toIndexed.reidx_reidx u' u f

theorem reidx_J (u : Δ' ⟶ Δ) (v : Δ ⟶ A) : F.reidx u (F.J v) = F.J (u ≫ v) :=
  F.toIndexed.reidx_pure u v

/-- (F1), left unit. -/
theorem J_bind (v : Δ ⟶ A) (g : F.Hom (Δ ⊗ A) B) :
    F.bind (F.J v) g = F.reidx (lift (𝟙 Δ) v) g := F.toIndexed.pure_bind v g

/-- (F1), right unit. -/
theorem bind_J_snd (f : F.Hom Δ A) : F.bind f (F.J (snd Δ A)) = f := F.toIndexed.bind_pure f

/-- (F2). -/
theorem bind_assoc (f : F.Hom Δ A) (g : F.Hom (Δ ⊗ A) B) (h : F.Hom (Δ ⊗ B) C) :
    F.bind (F.bind f g) h = F.bind f (F.bind g (F.reidx (fst Δ A ▷ B) h)) :=
  F.toIndexed.bind_assoc f g h

/-- (F3). -/
theorem reidx_bind (u : Δ' ⟶ Δ) (f : F.Hom Δ A) (g : F.Hom (Δ ⊗ A) B) :
    F.reidx u (F.bind f g) = F.bind (F.reidx u f) (F.reidx (u ▷ A) g) :=
  F.toIndexed.reidx_bind u f g

/-- (F4b) for a continuation that does not depend on the scrutinee. -/
theorem case_bind_wk (g₁ : F.Hom (Δ ⊗ A) C) (g₂ : F.Hom (Δ ⊗ B) C) (h : F.Hom (Δ ⊗ C) D) :
    F.bind (F.case g₁ g₂) (F.reidx (fst Δ (A ⊕ₒ B) ▷ C) h) =
      F.case (F.bind g₁ (F.reidx (fst Δ A ▷ C) h)) (F.bind g₂ (F.reidx (fst Δ B ▷ C) h)) :=
  F.toIndexed.case_bind_wk g₁ g₂ h

/-- Copairing of pure maps is the pure copairing. -/
theorem case_J (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    F.case (F.J f) (F.J g) = F.J (Distributive.case f g) := F.toIndexed.case_pure f g

/-- Reindexing along a pure copairing is the copairing of the reindexings. -/
theorem reidx_case_J (a : Δ ⊗ A ⟶ C) (b : Δ ⊗ B ⟶ C) (k : F.Hom C D) :
    F.reidx (Distributive.case a b) k = F.case (F.reidx a k) (F.reidx b k) :=
  F.toIndexed.reidx_case_pure a b k

/-- Composition is sequencing with a continuation that ignores the context. -/
theorem comp_eq_bind (f : F.Hom Δ A) (g : F.Hom A B) :
    F.comp f g = F.bind f (F.reidx (snd Δ A) g) := by
  change _ = F.comp (F.J _) (F.comp (F.act Δ f) (F.comp (F.J (snd Δ A)) g))
  rw [F.act_comp_J_snd_assoc, F.J_comp_comp, lift_snd, F.id_comp]

/-- Postcomposition with a pure map is sequencing with a pure continuation. -/
theorem comp_J (f : F.Hom Δ A) (w : A ⟶ B) :
    F.comp f (F.J w) = F.bind f (F.J (snd Δ A ≫ w)) := by
  rw [F.comp_eq_bind, F.reidx_J]

/-- Sequencing followed by a computation. -/
theorem bind_comp (f : F.Hom Δ A) (g : F.Hom (Δ ⊗ A) B) (k : F.Hom B C) :
    F.comp (F.bind f g) k = F.bind f (F.comp g k) := by
  change F.comp (F.comp _ (F.comp _ g)) k = F.comp _ (F.comp _ (F.comp g k))
  rw [F.assoc, F.assoc]

/-- Reindexing followed by a computation. -/
theorem reidx_comp (u : Δ' ⟶ Δ) (f : F.Hom Δ A) (k : F.Hom A B) :
    F.comp (F.reidx u f) k = F.reidx u (F.comp f k) :=
  F.assoc _ _ _

/-- Copairing in a context followed by a computation. -/
theorem case_comp (g₁ : F.Hom (Δ ⊗ A) C) (g₂ : F.Hom (Δ ⊗ B) C) (k : F.Hom C D) :
    F.comp (F.case g₁ g₂) k = F.case (F.comp g₁ k) (F.comp g₂ k) := by
  change F.comp (F.comp _ (F.copair g₁ g₂)) k = F.comp _ (F.copair _ _)
  rw [F.assoc, F.copair_comp]

/-- Reindexing a copairing along a left injection. -/
theorem reidx_inl_copair (u : Δ ⟶ A) (f : F.Hom A C) (g : F.Hom B C) :
    F.reidx (u ≫ Distributive.inl A B) (F.copair f g) = F.reidx u f := by
  rw [← F.reidx_reidx]
  exact congrArg (F.reidx u) (F.inl_copair f g)

/-- Reindexing a copairing along a right injection. -/
theorem reidx_inr_copair (u : Δ ⟶ B) (f : F.Hom A C) (g : F.Hom B C) :
    F.reidx (u ≫ Distributive.inr A B) (F.copair f g) = F.reidx u g := by
  rw [← F.reidx_reidx]
  exact congrArg (F.reidx u) (F.inr_copair f g)

end Ops

end Freyd

/-! ## Iteration -/

namespace ElgotFreyd

open Distributive

-- Context maps stay in the forms `u ▷ A` and `Γ ◁ f`; see `whiskerRight_comp_whiskerRight`.
attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc
  MonoidalCategory.tensor_whiskerLeft

attribute [local simp] whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc
  whisker_exchange_assoc tensorHom_def lift_fst_comp_snd lift_fst_snd_comp

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (F : ElgotFreyd.{w} V) {Δ Δ' A A' B C : V}

/-- The loop body `ĝ` of proofs.md §1.5: run `g` and, on `inr a'`, pair the new state with the
context. -/
def hat (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) : F.Hom (Δ ⊗ A) (B ⊕ₒ (Δ ⊗ A)) :=
  F.bind g (F.J (case (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A)) (fst Δ A ▷ A ≫ inr B (Δ ⊗ A))))

/-- The loop body `g̃` of proofs.md §1.5: as `ĝ`, but the exit value also carries the
context. -/
def tilde (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) : F.Hom (Δ ⊗ A) ((Δ ⊗ B) ⊕ₒ (Δ ⊗ A)) :=
  F.bind g (F.J (case (fst Δ A ▷ B ≫ inl (Δ ⊗ B) (Δ ⊗ A))
    (fst Δ A ▷ A ≫ inr (Δ ⊗ B) (Δ ⊗ A))))

/-- Iteration in a context, `g‡ = ĝ†` (proofs.md §1.5). -/
def iter (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) : F.Hom (Δ ⊗ A) B := F.dagger (F.hat g)

/-- `ĝ` followed by a computation. -/
theorem hat_comp (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) (k : F.Hom (B ⊕ₒ (Δ ⊗ A)) C) :
    F.comp (F.hat g) k =
      F.bind g (F.case (F.reidx (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A)) k)
        (F.reidx (fst Δ A ▷ A ≫ inr B (Δ ⊗ A)) k)) := by
  rw [hat, F.bind_comp, F.J_comp_eq_reidx, F.reidx_case_J]

/-- `ĝ` followed by a pure map. -/
theorem hat_J (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) (w : B ⊕ₒ (Δ ⊗ A) ⟶ C) :
    F.comp (F.hat g) (F.J w) =
      F.bind g (F.J (case (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A) ≫ w)
        (fst Δ A ▷ A ≫ inr B (Δ ⊗ A) ≫ w))) := by
  rw [hat, F.bind_comp, ← F.J_comp, Distributive.case_comp, Category.assoc, Category.assoc]

/-- `g̃` followed by a computation. -/
theorem tilde_comp (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) (k : F.Hom ((Δ ⊗ B) ⊕ₒ (Δ ⊗ A)) C) :
    F.comp (F.tilde g) k =
      F.bind g (F.case (F.reidx (fst Δ A ▷ B ≫ inl (Δ ⊗ B) (Δ ⊗ A)) k)
        (F.reidx (fst Δ A ▷ A ≫ inr (Δ ⊗ B) (Δ ⊗ A)) k)) := by
  rw [tilde, F.bind_comp, F.J_comp_eq_reidx, F.reidx_case_J]

/-- `g̃` followed by a pure map. -/
theorem tilde_J (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) (w : (Δ ⊗ B) ⊕ₒ (Δ ⊗ A) ⟶ C) :
    F.comp (F.tilde g) (F.J w) =
      F.bind g (F.J (case (fst Δ A ▷ B ≫ inl (Δ ⊗ B) (Δ ⊗ A) ≫ w)
        (fst Δ A ▷ A ≫ inr (Δ ⊗ B) (Δ ⊗ A) ≫ w))) := by
  rw [tilde, F.bind_comp, ← F.J_comp, Distributive.case_comp, Category.assoc, Category.assoc]

/-- (E1), fixpoint. -/
theorem iter_fix (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    F.iter g = F.bind g (F.case (F.J (snd (Δ ⊗ A) B)) (F.reidx (fst Δ A ▷ A) (F.iter g))) := by
  refine (F.fixpoint (F.hat g)).trans ?_
  rw [hat_comp, F.reidx_inl_copair, F.reidx_inr_copair, F.reidx_J, Category.comp_id]
  rfl

/-- `ĝ` unfolded to the operations of `F`. -/
theorem hat_eq (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    F.hat g = F.comp (F.J (lift (𝟙 (Δ ⊗ A)) (𝟙 (Δ ⊗ A)))) (F.comp (F.act (Δ ⊗ A) g)
      (F.J (case (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A)) (fst Δ A ▷ A ≫ inr B (Δ ⊗ A))))) := rfl

end ElgotFreyd

end SSA
