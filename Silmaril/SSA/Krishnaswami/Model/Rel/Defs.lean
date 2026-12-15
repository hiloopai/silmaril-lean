module

public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.Set.Basic
public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Rel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A model of the axioms: types and relations

`V` is the category of types.  A computation of type `A` in context `Δ` is a function
`Δ → Set A`: a relation, read as a nondeterministic partial function.  This is the Kleisli
structure of the powerset monad, with iteration given by reachability: `g‡` relates a state to
an exit `b` when some finite run of `g` from that state ends in `inl b`.

The model shows that the axioms of `Distributive` and `IndexedElgotFreyd` are consistent and not
degenerate: the denotation of a term is its input-output relation.
-/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

@[simp] theorem fst_apply {X Y : Type u} (p : X ⊗ Y) : fst X Y p = p.1 := rfl

@[simp] theorem snd_apply {X Y : Type u} (p : X ⊗ Y) : snd X Y p = p.2 := rfl

/-- Types form a distributive category: `PEmpty` is initial and `Sum` is the coproduct, in
every context. -/
instance distributive : Distributive (Type u) where
  zero := PEmpty
  sum A B := A ⊕ B
  inl _ _ := ↾Sum.inl
  inr _ _ := ↾Sum.inr
  case f g := ↾fun p => Sum.elim (fun a => f (p.1, a)) (fun b => g (p.1, b)) p.2
  inl_case _ _ := rfl
  inr_case _ _ := rfl
  case_ext {Δ A B C} h h' hl hr := by
    ext ⟨d, a | b⟩
    · exact congrArg (fun k : (Δ × A : Type u) ⟶ C => k ((d, a) : Δ × A)) hl
    · exact congrArg (fun k : (Δ × B : Type u) ⟶ C => k ((d, b) : Δ × B)) hr
  abort := ↾fun p => p.2.elim
  abort_ext _ _ := by ext ⟨_, e⟩; exact e.elim

/-! ## Relations -/

namespace Rel

variable {Δ Δ' A A' B C : Type u}

/-- The relation of a function. -/
def pure (v : Δ → A) : Δ → Set A := fun d => {v d}

/-- Relational composition, with the context kept. -/
def bind (f : Δ → Set A) (g : Δ × A → Set B) : Δ → Set B :=
  fun d => {b | ∃ a, a ∈ f d ∧ b ∈ g (d, a)}

/-- Case analysis on a sum. -/
def case (g₁ : Δ × A → Set C) (g₂ : Δ × B → Set C) : Δ × (A ⊕ B) → Set C :=
  fun p => Sum.elim (fun a => g₁ (p.1, a)) (fun b => g₂ (p.1, b)) p.2

/-- `Run g d a b`: some finite run of the loop body `g`, started in state `a`, exits with `b`. -/
inductive Run (g : Δ × A → Set (B ⊕ A)) (d : Δ) : A → B → Prop
  | done {a : A} {b : B} : Sum.inl b ∈ g (d, a) → Run g d a b
  | step {a a' : A} {b : B} : Sum.inr a' ∈ g (d, a) → Run g d a' b → Run g d a b

/-- Iteration: the exits reachable by a finite run. -/
def iter (g : Δ × A → Set (B ⊕ A)) : Δ × A → Set B := fun p => {b | Run g p.1 p.2 b}

theorem pure_bind (v : Δ → A) (g : Δ × A → Set B) : bind (pure v) g = fun d => g (d, v d) := by
  funext d; ext b; simp [bind, pure]

theorem bind_pure (f : Δ → Set A) : bind f (pure Prod.snd) = f := by
  funext d; ext b; simp [bind, pure]

/-- The codiagonal `(B + A) + A → B + A`. -/
def codiag : (B ⊕ A) ⊕ A → B ⊕ A := Sum.elim id Sum.inr

end Rel

end TypeModel

end SSA
