module

public import Silmaril.SSA.Krishnaswami.Cat.Distributive.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/IndexedFreyd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Indexed Freyd categories (proofs.md §1.1, §1.2)

An indexed Freyd category over a distributive category `V` axiomatises "computations of type `A`
in context `Δ`".  With iteration (`IndexedElgotFreyd`) it is what the soundness proofs use, and
nothing else: every model of the calculi enters the development only through this interface.
Earlier versions of this development called it a Kleisli structure.  `SSA/Cat/FreydEquiv.lean`
shows that it is a Freyd category with distributive coproducts, presented with the context as an
index.

The laws are numbered as in `notes/proofs.md` §1.1.  The sum laws (F4) are a universal property:
`Δ ⊗ (A ⊕ₒ B)` is a coproduct of `Δ ⊗ A` and `Δ ⊗ B` for computations as well as for pure maps,
and `Δ ⊗ 𝟘` is initial for computations.

Besides the two structures and their derived laws (§1.2), the file contains two general
constructions: `IndexedFreyd.copy` and `IndexedElgotFreyd.copy`, which replace the operations of
a structure by provably equal ones without changing the structure (`copy_eq`), and
`IterOn.ofEquiv`, the transport of an iteration operator along an isomorphism.
-/

@[expose] public section

universe w' w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-- An indexed Freyd category: the data and the laws (R), (F1)–(F4) of
proofs.md §1.1.  These are the laws of sequencing and of case analysis. -/
structure IndexedFreyd (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] where
  /-- computations of type `A` in context `Δ` -/
  Hom : V → V → Type w
  /-- reindexing along a pure map of contexts, `u* f` -/
  reidx {Δ' Δ A : V} (u : Δ' ⟶ Δ) : Hom Δ A → Hom Δ' A
  /-- pure maps as computations, `⌈v⌉` -/
  pure {Δ A : V} : (Δ ⟶ A) → Hom Δ A
  /-- sequencing, `f ▷ g` in the notes -/
  bind {Δ A B : V} : Hom Δ A → Hom (Δ ⊗ A) B → Hom Δ B
  /-- copairing of computations in a context, `[g₁, g₂]` -/
  case {Δ A B C : V} : Hom (Δ ⊗ A) C → Hom (Δ ⊗ B) C → Hom (Δ ⊗ (A ⊕ₒ B)) C
  /-- the computation out of `Δ ⊗ 𝟘`, `¡` -/
  abort {Δ C : V} : Hom (Δ ⊗ 𝟘_ V) C
  /-- (R) -/
  reidx_id {Δ A : V} (f : Hom Δ A) : reidx (𝟙 Δ) f = f
  /-- (R) -/
  reidx_comp {Δ'' Δ' Δ A : V} (u' : Δ'' ⟶ Δ') (u : Δ' ⟶ Δ) (f : Hom Δ A) :
    reidx (u' ≫ u) f = reidx u' (reidx u f)
  /-- (R) -/
  reidx_pure {Δ' Δ A : V} (u : Δ' ⟶ Δ) (v : Δ ⟶ A) : reidx u (pure v) = pure (u ≫ v)
  /-- (F1), left unit -/
  pure_bind {Δ A B : V} (v : Δ ⟶ A) (g : Hom (Δ ⊗ A) B) :
    bind (pure v) g = reidx (lift (𝟙 Δ) v) g
  /-- (F1), right unit -/
  bind_pure {Δ A : V} (f : Hom Δ A) : bind f (pure (snd Δ A)) = f
  /-- (F2), with the weakening of `h` written out -/
  bind_assoc {Δ A B C : V} (f : Hom Δ A) (g : Hom (Δ ⊗ A) B) (h : Hom (Δ ⊗ B) C) :
    bind (bind f g) h = bind f (bind g (reidx (fst Δ A ▷ B) h))
  /-- (F3) -/
  reidx_bind {Δ' Δ A B : V} (u : Δ' ⟶ Δ) (f : Hom Δ A) (g : Hom (Δ ⊗ A) B) :
    reidx u (bind f g) = bind (reidx u f) (reidx (u ▷ A) g)
  /-- (F4), existence -/
  inl_case {Δ A B C : V} (g₁ : Hom (Δ ⊗ A) C) (g₂ : Hom (Δ ⊗ B) C) :
    reidx (Δ ◁ Distributive.inl A B) (case g₁ g₂) = g₁
  /-- (F4), existence -/
  inr_case {Δ A B C : V} (g₁ : Hom (Δ ⊗ A) C) (g₂ : Hom (Δ ⊗ B) C) :
    reidx (Δ ◁ Distributive.inr A B) (case g₁ g₂) = g₂
  /-- (F4), uniqueness -/
  case_ext {Δ A B C : V} {g g' : Hom (Δ ⊗ (A ⊕ₒ B)) C}
    (hl : reidx (Δ ◁ Distributive.inl A B) g = reidx (Δ ◁ Distributive.inl A B) g')
    (hr : reidx (Δ ◁ Distributive.inr A B) g = reidx (Δ ◁ Distributive.inr A B) g') : g = g'
  /-- (F4), `Δ ⊗ 𝟘` is initial -/
  abort_ext {Δ C : V} (g g' : Hom (Δ ⊗ 𝟘_ V) C) : g = g'

/-- An indexed Elgot Freyd category over `V` (proofs.md §1.1): sequencing, case analysis and
iteration in a
context, with the laws (R), (F1)–(F5) and (E1)–(E4). -/
structure IndexedElgotFreyd (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] extends IndexedFreyd.{w} V where
  /-- iteration, `g‡`: run `g` on the state `A` until it exits with a `B` -/
  iter {Δ A B : V} : Hom (Δ ⊗ A) (B ⊕ₒ A) → Hom (Δ ⊗ A) B
  /-- (F5) -/
  reidx_iter {Δ' Δ A B : V} (u : Δ' ⟶ Δ) (g : Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    reidx (u ▷ A) (iter g) = iter (reidx (u ▷ A) g)
  /-- (E1), fixpoint -/
  iter_fix {Δ A B : V} (g : Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    iter g = bind g (case (pure (snd (Δ ⊗ A) B)) (reidx (fst Δ A ▷ A) (iter g)))
  /-- (E2), naturality -/
  iter_bind {Δ A B C : V} (g : Hom (Δ ⊗ A) (B ⊕ₒ A)) (h : Hom (Δ ⊗ B) C) :
    bind (iter g) (reidx (fst Δ A ▷ B) h) =
      iter (bind g (case
        (bind (reidx (fst Δ A ▷ B) h) (pure (snd ((Δ ⊗ A) ⊗ B) C ≫ Distributive.inl C A)))
        (pure (snd (Δ ⊗ A) A ≫ Distributive.inr C A))))
  /-- (E3), codiagonal -/
  iter_codiag {Δ A B : V} (g : Hom (Δ ⊗ A) ((B ⊕ₒ A) ⊕ₒ A)) :
    iter (iter g) =
      iter (bind g (pure (Distributive.case (snd (Δ ⊗ A) (B ⊕ₒ A))
        (snd (Δ ⊗ A) A ≫ Distributive.inr B A))))
  /-- (E4), uniformity -/
  iter_unif {Δ A A' B : V} (h : Δ ⊗ A ⟶ A') (g : Hom (Δ ⊗ A) (B ⊕ₒ A))
    (g' : Hom (Δ ⊗ A') (B ⊕ₒ A'))
    (hyp : bind g (case (pure (snd (Δ ⊗ A) B ≫ Distributive.inl B A'))
        (pure (fst Δ A ▷ A ≫ h ≫ Distributive.inr B A'))) = reidx (lift (fst Δ A) h) g') :
    iter g = reidx (lift (fst Δ A) h) (iter g')

/-- An iteration operator on an indexed Freyd category: the laws (F5) and (E1)–(E4). -/
structure IterOn {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    (K : IndexedFreyd.{w} V) where
  /-- iteration, `g‡` -/
  iter {Δ A B : V} : K.Hom (Δ ⊗ A) (B ⊕ₒ A) → K.Hom (Δ ⊗ A) B
  /-- (F5) -/
  reidx_iter {Δ' Δ A B : V} (u : Δ' ⟶ Δ) (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    K.reidx (u ▷ A) (iter g) = iter (K.reidx (u ▷ A) g)
  /-- (E1), fixpoint -/
  iter_fix {Δ A B : V} (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    iter g = K.bind g (K.case (K.pure (snd (Δ ⊗ A) B)) (K.reidx (fst Δ A ▷ A) (iter g)))
  /-- (E2), naturality -/
  iter_bind {Δ A B C : V} (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)) (h : K.Hom (Δ ⊗ B) C) :
    K.bind (iter g) (K.reidx (fst Δ A ▷ B) h) =
      iter (K.bind g (K.case
        (K.bind (K.reidx (fst Δ A ▷ B) h)
          (K.pure (snd ((Δ ⊗ A) ⊗ B) C ≫ Distributive.inl C A)))
        (K.pure (snd (Δ ⊗ A) A ≫ Distributive.inr C A))))
  /-- (E3), codiagonal -/
  iter_codiag {Δ A B : V} (g : K.Hom (Δ ⊗ A) ((B ⊕ₒ A) ⊕ₒ A)) :
    iter (iter g) =
      iter (K.bind g (K.pure (Distributive.case (snd (Δ ⊗ A) (B ⊕ₒ A))
        (snd (Δ ⊗ A) A ≫ Distributive.inr B A))))
  /-- (E4), uniformity -/
  iter_unif {Δ A A' B : V} (h : Δ ⊗ A ⟶ A') (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A))
    (g' : K.Hom (Δ ⊗ A') (B ⊕ₒ A'))
    (hyp : K.bind g (K.case (K.pure (snd (Δ ⊗ A) B ≫ Distributive.inl B A'))
        (K.pure (fst Δ A ▷ A ≫ h ≫ Distributive.inr B A'))) = K.reidx (lift (fst Δ A) h) g') :
    iter g = K.reidx (lift (fst Δ A) h) (iter g')

/-- An indexed Elgot Freyd category is an indexed Freyd category together with an iteration
operator. -/
def IndexedFreyd.withIter {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] (K : IndexedFreyd.{w} V) (it : IterOn K) : IndexedElgotFreyd.{w} V :=
  { K with
    iter := it.iter
    reidx_iter := it.reidx_iter
    iter_fix := it.iter_fix
    iter_bind := it.iter_bind
    iter_codiag := it.iter_codiag
    iter_unif := it.iter_unif }

namespace IndexedFreyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (K : IndexedFreyd.{w} V)

attribute [simp] reidx_id reidx_pure pure_bind bind_pure inl_case inr_case

/-- Two reindexings compose. -/
@[simp]
theorem reidx_reidx {Δ'' Δ' Δ A : V} (u' : Δ'' ⟶ Δ') (u : Δ' ⟶ Δ) (f : K.Hom Δ A) :
    K.reidx u' (K.reidx u f) = K.reidx (u' ≫ u) f :=
  (K.reidx_comp u' u f).symm

theorem reidx_congr {Δ' Δ A : V} {u u' : Δ' ⟶ Δ} (h : u = u') (f : K.Hom Δ A) :
    K.reidx u f = K.reidx u' f := by rw [h]

/-- (F4a): reindexing the context commutes with copairing. -/
theorem reidx_case {Δ' Δ A B C : V} (u : Δ' ⟶ Δ) (g₁ : K.Hom (Δ ⊗ A) C) (g₂ : K.Hom (Δ ⊗ B) C) :
    K.reidx (u ▷ (A ⊕ₒ B)) (K.case g₁ g₂) = K.case (K.reidx (u ▷ A) g₁) (K.reidx (u ▷ B) g₂) := by
  apply K.case_ext
  · rw [reidx_reidx, whisker_exchange, ← reidx_reidx, K.inl_case, K.inl_case]
  · rw [reidx_reidx, whisker_exchange, ← reidx_reidx, K.inr_case, K.inr_case]

/-- (F4a) read from right to left; this is the direction `simp` uses. -/
@[simp]
theorem case_reidx_whiskerRight {Δ' Δ A B C : V} (u : Δ' ⟶ Δ) (g₁ : K.Hom (Δ ⊗ A) C)
    (g₂ : K.Hom (Δ ⊗ B) C) :
    K.case (K.reidx (u ▷ A) g₁) (K.reidx (u ▷ B) g₂) = K.reidx (u ▷ (A ⊕ₒ B)) (K.case g₁ g₂) :=
  (K.reidx_case u g₁ g₂).symm

/-- Any two computations out of `Δ ⊗ 𝟘` are equal; stated for a reindexed `abort`, for `simp`. -/
@[simp]
theorem reidx_abort {Δ' Δ C : V} (u : Δ' ⊗ 𝟘_ V ⟶ Δ ⊗ 𝟘_ V) :
    K.reidx u (K.abort : K.Hom (Δ ⊗ 𝟘_ V) C) = K.abort :=
  K.abort_ext _ _

/-- Reindexing `abort` depends only on the `𝟘` component of the map. -/
theorem reidx_lift_abort {Γ Δ C : V} (u : Γ ⟶ Δ) (v : Γ ⟶ 𝟘_ V) :
    K.reidx (lift u v) (K.abort : K.Hom (Δ ⊗ 𝟘_ V) C) = K.reidx (lift (𝟙 Γ) v) K.abort := by
  have h : lift u v = lift (𝟙 Γ) v ≫ u ▷ 𝟘_ V := by simp
  rw [h, ← reidx_reidx, reidx_abort]

/-- A context with a map to `𝟘` admits at most one computation of each type. -/
theorem hom_ext_of_zero {Γ C : V} (v : Γ ⟶ 𝟘_ V) (f g : K.Hom Γ C) : f = g := by
  have h : ∀ k : K.Hom Γ C, k = K.reidx (lift (𝟙 Γ) v) (K.reidx (fst Γ (𝟘_ V)) k) := by
    intro k; simp
  rw [h f, h g, K.abort_ext (K.reidx (fst Γ (𝟘_ V)) f) (K.reidx (fst Γ (𝟘_ V)) g)]

/-- Nothing runs after `abort`. -/
@[simp]
theorem abort_bind {Δ A B : V} (g : K.Hom ((Δ ⊗ 𝟘_ V) ⊗ A) B) :
    K.bind (K.abort : K.Hom (Δ ⊗ 𝟘_ V) A) g = K.abort :=
  K.abort_ext _ _

/-- (F4b): sequencing after a copairing. -/
theorem case_bind {Δ A B C D : V} (g₁ : K.Hom (Δ ⊗ A) C) (g₂ : K.Hom (Δ ⊗ B) C)
    (h : K.Hom ((Δ ⊗ (A ⊕ₒ B)) ⊗ C) D) :
    K.bind (K.case g₁ g₂) h =
      K.case (K.bind g₁ (K.reidx ((Δ ◁ Distributive.inl A B) ▷ C) h))
        (K.bind g₂ (K.reidx ((Δ ◁ Distributive.inr A B) ▷ C) h)) := by
  apply K.case_ext
  · rw [K.reidx_bind, K.inl_case, K.inl_case]
  · rw [K.reidx_bind, K.inr_case, K.inr_case]

/-- (F4b) for a continuation that does not depend on the scrutinee. -/
theorem case_bind_wk {Δ A B C D : V} (g₁ : K.Hom (Δ ⊗ A) C) (g₂ : K.Hom (Δ ⊗ B) C)
    (h : K.Hom (Δ ⊗ C) D) :
    K.bind (K.case g₁ g₂) (K.reidx (fst Δ (A ⊕ₒ B) ▷ C) h) =
      K.case (K.bind g₁ (K.reidx (fst Δ A ▷ C) h)) (K.bind g₂ (K.reidx (fst Δ B ▷ C) h)) := by
  rw [K.case_bind, reidx_reidx, reidx_reidx, ← comp_whiskerRight, ← comp_whiskerRight,
    whiskerLeft_fst, whiskerLeft_fst]

/-- (F4c), left injection. -/
@[simp]
theorem lift_inl_case {Γ Δ A B C : V} (u : Γ ⟶ Δ) (v : Γ ⟶ A) (g₁ : K.Hom (Δ ⊗ A) C)
    (g₂ : K.Hom (Δ ⊗ B) C) :
    K.reidx (lift u (v ≫ Distributive.inl A B)) (K.case g₁ g₂) = K.reidx (lift u v) g₁ := by
  rw [← lift_whiskerLeft, ← reidx_reidx, K.inl_case]

/-- (F4c), right injection. -/
@[simp]
theorem lift_inr_case {Γ Δ A B C : V} (u : Γ ⟶ Δ) (v : Γ ⟶ B) (g₁ : K.Hom (Δ ⊗ A) C)
    (g₂ : K.Hom (Δ ⊗ B) C) :
    K.reidx (lift u (v ≫ Distributive.inr A B)) (K.case g₁ g₂) = K.reidx (lift u v) g₂ := by
  rw [← lift_whiskerLeft, ← reidx_reidx, K.inr_case]

/-- (F4d): η for copairing. -/
@[simp]
theorem case_eta {Δ A B C : V} (g : K.Hom (Δ ⊗ (A ⊕ₒ B)) C) :
    K.case (K.reidx (Δ ◁ Distributive.inl A B) g) (K.reidx (Δ ◁ Distributive.inr A B) g) = g :=
  K.case_ext (by simp) (by simp)

/-- Copairing of pure maps is the pure copairing. -/
theorem case_pure {Δ A B C : V} (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    K.case (K.pure f) (K.pure g) = K.pure (Distributive.case f g) :=
  K.case_ext (by simp) (by simp)

/-- The computation out of `Δ ⊗ 𝟘` is pure. -/
theorem abort_eq_pure {Δ C : V} : (K.abort : K.Hom (Δ ⊗ 𝟘_ V) C) = K.pure Distributive.abort :=
  K.abort_ext _ _

/-- (F6): binding the last variable again does nothing. -/
theorem pure_snd_bind {Γ A B : V} (g : K.Hom (Γ ⊗ A) B) :
    K.bind (K.pure (snd Γ A)) (K.reidx (fst Γ A ▷ A) g) = g := by
  rw [K.pure_bind, reidx_reidx]
  have : lift (𝟙 (Γ ⊗ A)) (snd Γ A) ≫ fst Γ A ▷ A = 𝟙 _ := by ext <;> simp
  rw [this, K.reidx_id]

/-- (F1) for two pure maps. -/
theorem pure_bind_pure {Δ A B : V} (v : Δ ⟶ A) (w : Δ ⊗ A ⟶ B) :
    K.bind (K.pure v) (K.pure w) = K.pure (lift (𝟙 Δ) v ≫ w) := by
  rw [K.pure_bind, K.reidx_pure]

end IndexedFreyd

namespace IndexedElgotFreyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (K : IndexedElgotFreyd.{w} V)

/-- (F5) read from right to left; this is the direction `simp` uses. -/
@[simp]
theorem iter_reidx_whiskerRight {Δ' Δ A B : V} (u : Δ' ⟶ Δ) (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    K.iter (K.reidx (u ▷ A) g) = K.reidx (u ▷ A) (K.iter g) :=
  (K.reidx_iter u g).symm

end IndexedElgotFreyd

/-! ## Copies with prescribed operations

`K.copy reidx' h_reidx pure' h_pure …` is `K` with each operation replaced by a given one that
is provably equal to it.  The laws are those of `K`, transported along the equations.  The copy
is equal to `K`, but its operations unfold to the given ones by `rfl`.
`SSA/Cat/MonadFreyd.lean` uses this to present the indexed Freyd category of a strong monad,
which is obtained from its Freyd category, with operations written with the monad. -/

section Copy

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- A copy of an indexed Freyd category `K` with the same computations and with new definitions
of its operations, each provably equal to the operation of `K` it replaces.  The copy is equal
to `K` (`IndexedFreyd.copy_eq`); it is used to give the operations of a constructed indexed
Freyd category the definitional unfoldings one wants.  This is the analogue of the `copy`
definitions of Mathlib.  No equation is asked for `abort'`: any two computations out of
`Δ ⊗ 𝟘` are equal. -/
protected def IndexedFreyd.copy (K : IndexedFreyd.{w} V)
    (reidx' : ∀ {Δ' Δ A : V}, (Δ' ⟶ Δ) → K.Hom Δ A → K.Hom Δ' A)
    (h_reidx : @reidx' = @K.reidx)
    (pure' : ∀ {Δ A : V}, (Δ ⟶ A) → K.Hom Δ A)
    (h_pure : @pure' = @K.pure)
    (bind' : ∀ {Δ A B : V}, K.Hom Δ A → K.Hom (Δ ⊗ A) B → K.Hom Δ B)
    (h_bind : @bind' = @K.bind)
    (case' : ∀ {Δ A B C : V}, K.Hom (Δ ⊗ A) C → K.Hom (Δ ⊗ B) C → K.Hom (Δ ⊗ (A ⊕ₒ B)) C)
    (h_case : @case' = @K.case)
    (abort' : ∀ {Δ C : V}, K.Hom (Δ ⊗ 𝟘_ V) C) : IndexedFreyd.{w} V where
  Hom := K.Hom
  reidx := reidx'
  pure := pure'
  bind := bind'
  case := case'
  abort := abort'
  reidx_id := by subst h_reidx; exact K.reidx_id
  reidx_comp := by subst h_reidx; exact K.reidx_comp
  reidx_pure := by subst h_reidx h_pure; exact K.reidx_pure
  pure_bind := by subst h_reidx h_pure h_bind; exact K.pure_bind
  bind_pure := by subst h_pure h_bind; exact K.bind_pure
  bind_assoc := by subst h_reidx h_bind; exact K.bind_assoc
  reidx_bind := by subst h_reidx h_bind; exact K.reidx_bind
  inl_case := by subst h_reidx h_case; exact K.inl_case
  inr_case := by subst h_reidx h_case; exact K.inr_case
  case_ext := by subst h_reidx; exact K.case_ext
  abort_ext := K.abort_ext

/-- A copy of an indexed Freyd category is equal to it. -/
theorem IndexedFreyd.copy_eq (K : IndexedFreyd.{w} V)
    (reidx' : ∀ {Δ' Δ A : V}, (Δ' ⟶ Δ) → K.Hom Δ A → K.Hom Δ' A)
    (h_reidx : @reidx' = @K.reidx)
    (pure' : ∀ {Δ A : V}, (Δ ⟶ A) → K.Hom Δ A)
    (h_pure : @pure' = @K.pure)
    (bind' : ∀ {Δ A B : V}, K.Hom Δ A → K.Hom (Δ ⊗ A) B → K.Hom Δ B)
    (h_bind : @bind' = @K.bind)
    (case' : ∀ {Δ A B C : V}, K.Hom (Δ ⊗ A) C → K.Hom (Δ ⊗ B) C → K.Hom (Δ ⊗ (A ⊕ₒ B)) C)
    (h_case : @case' = @K.case)
    (abort' : ∀ {Δ C : V}, K.Hom (Δ ⊗ 𝟘_ V) C) :
    K.copy reidx' h_reidx pure' h_pure bind' h_bind case' h_case abort' = K := by
  have h_abort : @abort' = @K.abort := by funext Δ C; exact K.abort_ext _ _
  subst h_reidx h_pure h_bind h_case h_abort
  rfl

/-- A copy of an indexed Elgot Freyd category `K` with the same computations and with new
definitions of its operations, each provably equal to the operation of `K` it replaces.  The
copy is equal to `K` (`IndexedElgotFreyd.copy_eq`), and its underlying indexed Freyd category is
the copy of that of `K` (`IndexedElgotFreyd.copy_toIndexedFreyd`). -/
protected def IndexedElgotFreyd.copy (K : IndexedElgotFreyd.{w} V)
    (reidx' : ∀ {Δ' Δ A : V}, (Δ' ⟶ Δ) → K.Hom Δ A → K.Hom Δ' A)
    (h_reidx : @reidx' = @K.reidx)
    (pure' : ∀ {Δ A : V}, (Δ ⟶ A) → K.Hom Δ A)
    (h_pure : @pure' = @K.pure)
    (bind' : ∀ {Δ A B : V}, K.Hom Δ A → K.Hom (Δ ⊗ A) B → K.Hom Δ B)
    (h_bind : @bind' = @K.bind)
    (case' : ∀ {Δ A B C : V}, K.Hom (Δ ⊗ A) C → K.Hom (Δ ⊗ B) C → K.Hom (Δ ⊗ (A ⊕ₒ B)) C)
    (h_case : @case' = @K.case)
    (abort' : ∀ {Δ C : V}, K.Hom (Δ ⊗ 𝟘_ V) C)
    (iter' : ∀ {Δ A B : V}, K.Hom (Δ ⊗ A) (B ⊕ₒ A) → K.Hom (Δ ⊗ A) B)
    (h_iter : @iter' = @K.iter) : IndexedElgotFreyd.{w} V where
  toIndexedFreyd :=
    K.toIndexedFreyd.copy reidx' h_reidx pure' h_pure bind' h_bind case' h_case abort'
  iter := iter'
  reidx_iter := by subst h_reidx h_iter; exact K.reidx_iter
  iter_fix := by subst h_reidx h_pure h_bind h_case h_iter; exact K.iter_fix
  iter_bind := by subst h_reidx h_pure h_bind h_case h_iter; exact K.iter_bind
  iter_codiag := by subst h_pure h_bind h_iter; exact K.iter_codiag
  iter_unif := by subst h_reidx h_pure h_bind h_case h_iter; exact K.iter_unif

/-- The indexed Freyd category underlying a copy is the copy of the underlying indexed Freyd
category. -/
theorem IndexedElgotFreyd.copy_toIndexedFreyd (K : IndexedElgotFreyd.{w} V)
    (reidx' : ∀ {Δ' Δ A : V}, (Δ' ⟶ Δ) → K.Hom Δ A → K.Hom Δ' A)
    (h_reidx : @reidx' = @K.reidx)
    (pure' : ∀ {Δ A : V}, (Δ ⟶ A) → K.Hom Δ A)
    (h_pure : @pure' = @K.pure)
    (bind' : ∀ {Δ A B : V}, K.Hom Δ A → K.Hom (Δ ⊗ A) B → K.Hom Δ B)
    (h_bind : @bind' = @K.bind)
    (case' : ∀ {Δ A B C : V}, K.Hom (Δ ⊗ A) C → K.Hom (Δ ⊗ B) C → K.Hom (Δ ⊗ (A ⊕ₒ B)) C)
    (h_case : @case' = @K.case)
    (abort' : ∀ {Δ C : V}, K.Hom (Δ ⊗ 𝟘_ V) C)
    (iter' : ∀ {Δ A B : V}, K.Hom (Δ ⊗ A) (B ⊕ₒ A) → K.Hom (Δ ⊗ A) B)
    (h_iter : @iter' = @K.iter) :
    (K.copy reidx' h_reidx pure' h_pure bind' h_bind case' h_case abort' iter'
      h_iter).toIndexedFreyd =
      K.toIndexedFreyd.copy reidx' h_reidx pure' h_pure bind' h_bind case' h_case abort' :=
  rfl

/-- A copy of an indexed Elgot Freyd category is equal to it. -/
theorem IndexedElgotFreyd.copy_eq (K : IndexedElgotFreyd.{w} V)
    (reidx' : ∀ {Δ' Δ A : V}, (Δ' ⟶ Δ) → K.Hom Δ A → K.Hom Δ' A)
    (h_reidx : @reidx' = @K.reidx)
    (pure' : ∀ {Δ A : V}, (Δ ⟶ A) → K.Hom Δ A)
    (h_pure : @pure' = @K.pure)
    (bind' : ∀ {Δ A B : V}, K.Hom Δ A → K.Hom (Δ ⊗ A) B → K.Hom Δ B)
    (h_bind : @bind' = @K.bind)
    (case' : ∀ {Δ A B C : V}, K.Hom (Δ ⊗ A) C → K.Hom (Δ ⊗ B) C → K.Hom (Δ ⊗ (A ⊕ₒ B)) C)
    (h_case : @case' = @K.case)
    (abort' : ∀ {Δ C : V}, K.Hom (Δ ⊗ 𝟘_ V) C)
    (iter' : ∀ {Δ A B : V}, K.Hom (Δ ⊗ A) (B ⊕ₒ A) → K.Hom (Δ ⊗ A) B)
    (h_iter : @iter' = @K.iter) :
    K.copy reidx' h_reidx pure' h_pure bind' h_bind case' h_case abort' iter' h_iter =
      K := by
  have h_abort : @abort' = @K.abort := by funext Δ C; exact K.abort_ext _ _
  subst h_reidx h_pure h_bind h_case h_abort h_iter
  rfl

end Copy

/-! ## Transport of iteration along an isomorphism -/

/-- An isomorphism of indexed Freyd categories: bijections between the sets of
computations that commute with reindexing, pure maps, sequencing and case analysis. -/
structure IndexedFreyd.Equiv {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] (K : IndexedFreyd.{w} V) (K' : IndexedFreyd.{w'} V) where
  fwd {Δ A : V} : K.Hom Δ A → K'.Hom Δ A
  inv {Δ A : V} : K'.Hom Δ A → K.Hom Δ A
  inv_fwd {Δ A : V} (f : K.Hom Δ A) : inv (fwd f) = f
  fwd_inv {Δ A : V} (f : K'.Hom Δ A) : fwd (inv f) = f
  fwd_reidx {Δ' Δ A : V} (u : Δ' ⟶ Δ) (f : K.Hom Δ A) : fwd (K.reidx u f) = K'.reidx u (fwd f)
  fwd_pure {Δ A : V} (v : Δ ⟶ A) : fwd (K.pure v) = K'.pure v
  fwd_bind {Δ A B : V} (f : K.Hom Δ A) (g : K.Hom (Δ ⊗ A) B) :
    fwd (K.bind f g) = K'.bind (fwd f) (fwd g)
  fwd_case {Δ A B C : V} (g₁ : K.Hom (Δ ⊗ A) C) (g₂ : K.Hom (Δ ⊗ B) C) :
    fwd (K.case g₁ g₂) = K'.case (fwd g₁) (fwd g₂)

theorem IndexedFreyd.Equiv.fwd_injective {V : Type u} [Category.{v} V]
    [CartesianMonoidalCategory V] [Distributive V] {K : IndexedFreyd.{w} V}
    {K' : IndexedFreyd.{w'} V} (e : K.Equiv K') {Δ A : V} {f g : K.Hom Δ A}
    (h : e.fwd f = e.fwd g) : f = g := by
  rw [← e.inv_fwd f, h, e.inv_fwd]

/-- An iteration operator transported along an isomorphism of indexed Freyd categories. -/
def IterOn.ofEquiv {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    {K : IndexedFreyd.{w} V} (K' : IndexedElgotFreyd.{w'} V)
    (e : K.Equiv K'.toIndexedFreyd) : IterOn K where
  iter g := e.inv (K'.iter (e.fwd g))
  reidx_iter u g := by
    apply e.fwd_injective
    simp only [e.fwd_inv, e.fwd_reidx]
    exact K'.reidx_iter u _
  iter_fix g := by
    apply e.fwd_injective
    simp only [e.fwd_inv, e.fwd_reidx, e.fwd_bind, e.fwd_case, e.fwd_pure]
    exact K'.iter_fix _
  iter_bind g h := by
    apply e.fwd_injective
    simp only [e.fwd_inv, e.fwd_reidx, e.fwd_bind, e.fwd_case, e.fwd_pure]
    exact K'.iter_bind _ _
  iter_codiag g := by
    apply e.fwd_injective
    simp only [e.fwd_inv, e.fwd_bind, e.fwd_pure]
    exact K'.iter_codiag _
  iter_unif h g g' hyp := by
    apply e.fwd_injective
    simp only [e.fwd_inv, e.fwd_reidx]
    exact K'.iter_unif h _ _ (by simpa only [e.fwd_reidx, e.fwd_bind, e.fwd_case, e.fwd_pure] using congrArg e.fwd hyp)

end SSA
