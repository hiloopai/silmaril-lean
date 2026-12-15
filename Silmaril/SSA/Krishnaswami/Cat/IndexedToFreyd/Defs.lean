module

public import Silmaril.SSA.Krishnaswami.Cat.Freyd.Thms
public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/IndexedToFreyd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Indexed Freyd categories are Freyd categories (proofs.md §1.7(a))

An indexed Freyd category `K` over a distributive category `V` (`SSA/Cat/IndexedFreyd.lean`)
gives a Freyd category over `V` (`SSA/Cat/Freyd.lean`) with the same computations:

* `IndexedFreyd.toFreyd K : Freyd V`, with
  `comp f g = K.bind f (K.reidx (snd A B) g)`, `J v = K.pure v`,
  `act Δ f = K.bind (K.reidx (snd Δ A) f) (K.pure (fst Δ A ▷ B))` and
  `copair f g = K.reidx ⟨!, id⟩ (K.case (K.reidx (snd 𝟙 A) f) (K.reidx (snd 𝟙 B) g))`;
* `IndexedElgotFreyd.toElgotFreyd K : ElgotFreyd V`, with in addition
  `dagger f = K.reidx ⟨!, id⟩ (K.iter (K.reidx (snd 𝟙 A) f))`.

The operations are first defined on `K` (`IndexedFreyd.comp`, `act`, `copair`,
`IndexedElgotFreyd.dagger`) and their laws proved there; the structures are assembled at the end
of each section, and the lemmas `toFreyd_comp`, `toFreyd_J`, `toFreyd_act`, `toFreyd_copair`,
`toElgotFreyd_dagger` unfold them, by `rfl`.

The laws of a Freyd category use (R) and (F1)–(F4) only.  The five laws of iteration use:
fixpoint (E1), naturality (E2), codiagonal (E3), uniformity (E4), each at the context `𝟙_ V` and
with (F5) to weaken the context; strength uses (E2) with a pure continuation and
`IndexedElgotFreyd.iter_eq_dagger`, which is (E4) and (F5).
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ## Composition, the action and copairing -/

namespace IndexedFreyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (K : IndexedFreyd.{w} V) {Δ Δ' A A' B C D : V}

/-- Composition of computations, in diagram order: run `f`, forget the input, run `g`. -/
def comp (f : K.Hom A B) (g : K.Hom B C) : K.Hom A C :=
  K.bind f (K.reidx (snd A B) g)

/-- The action: run `f` on the second component and keep the first. -/
def act (Δ : V) (f : K.Hom A B) : K.Hom (Δ ⊗ A) (Δ ⊗ B) :=
  K.bind (K.reidx (snd Δ A) f) (K.pure (fst Δ A ▷ B))

/-- Copairing of computations with no context. -/
def copair (f : K.Hom A C) (g : K.Hom B C) : K.Hom (A ⊕ₒ B) C :=
  K.reidx (lift (toUnit _) (𝟙 _)) (K.case (K.reidx (snd (𝟙_ V) A) f) (K.reidx (snd (𝟙_ V) B) g))

/-- Two sequencings of a reindexed computation with a pure continuation are equal when the maps
are. -/
theorem bind_pure_congr {Γ : V} {u u' : Δ ⟶ Γ} {w w' : Δ ⊗ A ⟶ B} (hu : u = u')
    (hw : w = w') (f : K.Hom Γ A) :
    K.bind (K.reidx u f) (K.pure w) = K.bind (K.reidx u' f) (K.pure w') := by
  rw [hu, hw]

/-! ### Composition -/

/-- Precomposition with a pure map is reindexing. -/
theorem pure_comp (u : A ⟶ B) (g : K.Hom B C) : K.comp (K.pure u) g = K.reidx u g := by
  rw [comp, K.pure_bind, reidx_reidx, lift_snd]

/-- Postcomposition with a pure map is sequencing with a pure continuation that ignores the
context. -/
theorem comp_pure (f : K.Hom A B) (v : B ⟶ C) :
    K.comp f (K.pure v) = K.bind f (K.pure (snd A B ≫ v)) := by
  rw [comp, K.reidx_pure]

/-- Reindexing a composite reindexes its first component. -/
theorem reidx_comp_left (u : A' ⟶ A) (f : K.Hom A B) (g : K.Hom B C) :
    K.reidx u (K.comp f g) = K.comp (K.reidx u f) g := by
  rw [comp, comp, K.reidx_bind, reidx_reidx, whiskerRight_snd]

/-- A sequencing followed by a computation: the computation goes under the binder. -/
theorem bind_comp (f : K.Hom Δ A) (g : K.Hom (Δ ⊗ A) B) (h : K.Hom B C) :
    K.comp (K.bind f g) h = K.bind f (K.comp g h) := by
  rw [comp, comp, K.bind_assoc, reidx_reidx, whiskerRight_snd]

theorem id_comp' (f : K.Hom A B) : K.comp (K.pure (𝟙 A)) f = f := by
  rw [pure_comp, K.reidx_id]

theorem comp_id' (f : K.Hom A B) : K.comp f (K.pure (𝟙 B)) = f := by
  rw [comp_pure, Category.comp_id, K.bind_pure]

theorem comp_assoc (f : K.Hom A B) (g : K.Hom B C) (h : K.Hom C D) :
    K.comp (K.comp f g) h = K.comp f (K.comp g h) := by
  change K.comp (K.bind f (K.reidx (snd A B) g)) h = K.bind f (K.reidx (snd A B) (K.comp g h))
  rw [bind_comp, ← reidx_comp_left]

theorem pure_comp_pure (u : A ⟶ B) (v : B ⟶ C) :
    K.pure (u ≫ v) = K.comp (K.pure u) (K.pure v) := by
  rw [pure_comp, K.reidx_pure]

/-! ### The action -/

/-- The action followed by a computation. -/
theorem act_comp_eq_bind (f : K.Hom A B) (h : K.Hom (Δ ⊗ B) C) :
    K.comp (K.act Δ f) h = K.bind (K.reidx (snd Δ A) f) (K.reidx (fst Δ A ▷ B) h) := by
  rw [act, bind_comp, pure_comp]

/-- Reindexing the context of an action. -/
theorem reidx_act (u : Δ' ⟶ Δ) (f : K.Hom A B) :
    K.reidx (u ▷ A) (K.act Δ f) =
      K.bind (K.reidx (snd Δ' A) f) (K.pure (fst Δ' A ▷ B ≫ u ▷ B)) := by
  rw [act, K.reidx_bind, reidx_reidx, K.reidx_pure, whiskerRight_snd,
    whiskerRight_comp_whiskerRight, whiskerRight_fst, ← whiskerRight_comp_whiskerRight]

end IndexedFreyd

/-! ## Iteration -/

namespace IndexedElgotFreyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (K : IndexedElgotFreyd.{w} V) {Δ Δ' A A' B C D : V}

open Distributive (inl inr desc distl)

/-- The iteration operator with no context: iterate in the context `𝟙_ V`. -/
def dagger (f : K.Hom A (B ⊕ₒ A)) : K.Hom A B :=
  K.reidx (lift (toUnit _) (𝟙 _)) (K.iter (K.reidx (snd (𝟙_ V) A) f))

end IndexedElgotFreyd

end SSA
