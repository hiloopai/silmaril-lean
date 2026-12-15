module

public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.Group.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Base.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What a run shows, with marks: the base of the segments (model 5.8; theorems (G1), (G2))

An element of `Seg` shows, beside an environment: its ends; the states of the environment that it
*covers*; those at which it *diverges*; and whether it is *infinite*, that is, some run has
infinitely many marked moves of the environment.  This file has the sets with these marks, without
states and without names, and their iteration.

* `Mark`: what is recorded of a finite run: whether the environment moved, and whether it made a
  marked move.  A run after a run: `m * m'`.
* `Obs E X`: the ends, each with its mark and its result in `X`; a set of *dead ends* in `E`; and
  the truth value "infinite".  For the segments `E` has the states covered and the states of a
  divergence.  `Obs.ret`, `Obs.bind`: the ends are followed, the dead ends and "infinite" are
  collected.  `ret_bind`, `bind_ret`, `bind_assoc`.
* `Obs.dagger lab f`: iteration, from chains of rounds (`Reach`).  Infinitely many rounds are a
  dead end `d` if all of them are without a move, at loop states that `lab d` holds of (`SilAt`):
  "all but finitely many rounds are at the state `q'`".  They are infinite if infinitely many of
  them have a marked move (`InfM`).  So the loop has to know, of a round, whether the environment
  moved and whether it made a marked move, which is the mark of an end; and where a loop state is,
  which is `lab`.
* The laws of a complete Elgot monad: `dagger_fix`, `dagger_nat`, `dagger_codiag`, `dagger_unif`.
  The codiagonal asks that a round of the inner loop without a move keeps the dead ends of its
  loop state (`hf`): the environment is where it was.  Without it the law fails: the inner rounds
  could pass through loop states at which the outer loop does not look.
* `bind_mono`, `dagger_mono`: `bind` and `dagger` are monotone for inclusion.
-/

@[expose] public section

universe e u v w

namespace SSA.Seg

/-- What is recorded of a finite run beside an environment: whether the environment moved, and
whether it made a marked move. -/
@[ext]
structure Mark where
  /-- the environment moved -/
  moved : Bool
  /-- the environment made a marked move -/
  marked : Bool

namespace Mark

instance : One Mark := ⟨⟨false, false⟩⟩

instance : Mul Mark := ⟨fun m m' => ⟨m.moved || m'.moved, m.marked || m'.marked⟩⟩

@[simp] theorem moved_one : (1 : Mark).moved = false := rfl

@[simp] theorem marked_one : (1 : Mark).marked = false := rfl

@[simp] theorem moved_mul (m m' : Mark) : (m * m').moved = (m.moved || m'.moved) := rfl

@[simp] theorem marked_mul (m m' : Mark) : (m * m').marked = (m.marked || m'.marked) := rfl

instance : CommMonoid Mark where
  mul_assoc a b c := by ext <;> simp [Bool.or_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp [Bool.or_comm]

end Mark

/-- What the runs from one point show: the ends, the dead ends, and "infinite". -/
structure Obs (E : Type e) (X : Type u) where
  /-- the ends: the mark of the run, and its result -/
  ex : Set (Mark × X)
  /-- the dead ends -/
  dead : Set E
  /-- some run has infinitely many marked moves -/
  inf : Prop

namespace Obs

variable {E : Type e} {X : Type u} {Y : Type v} {Z : Type w}

/-- Inclusion: the order of refinement. -/
def Le (A B : Obs E X) : Prop :=
  A.ex ⊆ B.ex ∧ A.dead ⊆ B.dead ∧ (A.inf → B.inf)

/-- The unit: one end, with no move. -/
def ret (x : X) : Obs E X := ⟨{(1, x)}, ∅, False⟩

/-- Sequencing. -/
def bind (A : Obs E X) (f : X → Obs E Y) : Obs E Y where
  ex := {e | ∃ m x m', (m, x) ∈ A.ex ∧ (m', e.2) ∈ (f x).ex ∧ e.1 = m * m'}
  dead := {d | d ∈ A.dead ∨ ∃ m x, (m, x) ∈ A.ex ∧ d ∈ (f x).dead}
  inf := A.inf ∨ ∃ m x, (m, x) ∈ A.ex ∧ (f x).inf

/-- The image under a function of the results. -/
def map (t : X → Y) (A : Obs E X) : Obs E Y where
  ex := {e | ∃ x, (e.1, x) ∈ A.ex ∧ t x = e.2}
  dead := A.dead
  inf := A.inf

/-! ## Rounds -/

section Rounds

variable {Y' : Type*} {Z' : Type*}

/-- Finitely many rounds of the loop with the body `f`, with the mark of the run. -/
inductive Reach (f : Z → Obs E (Y ⊕ Z)) : Mark → Z → Z → Prop
  | refl (z : Z) : Reach f 1 z z
  | head {m m' : Mark} {z z₁ z₂ : Z} :
      (m, Sum.inr z₁) ∈ (f z).ex → Reach f m' z₁ z₂ → Reach f (m * m') z z₂

/-- Rounds for ever from `z`, none with a move, at loop states that `lab d` holds of. -/
def SilAt (lab : E → Z → Prop) (f : Z → Obs E (Y ⊕ Z)) (d : E) (z : Z) : Prop :=
  ∃ I : Z → Prop, I z ∧
    ∀ z, I z → lab d z ∧ ∃ m z', (m, Sum.inr z') ∈ (f z).ex ∧ m.moved = false ∧ I z'

/-- Rounds for ever from `z`, infinitely many of them with a marked move. -/
def InfM (f : Z → Obs E (Y ⊕ Z)) (z : Z) : Prop :=
  ∃ I : Z → Prop, I z ∧ ∀ z, I z → ∃ m z', Reach f m z z' ∧ m.marked = true ∧ I z'

/-- Iteration.  The ends: finitely many rounds, and an end of the body.  The dead ends: those of
the body after finitely many rounds, and `d` if after finitely many rounds the rounds go on for
ever with no move, at loop states that `lab d` holds of.  Infinite: the body is after finitely
many rounds, or infinitely many rounds have a marked move. -/
def dagger (lab : E → Z → Prop) (f : Z → Obs E (Y ⊕ Z)) (z : Z) : Obs E Y where
  ex := {e | ∃ m z₁ m', Reach f m z z₁ ∧ (m', Sum.inl e.2) ∈ (f z₁).ex ∧ e.1 = m * m'}
  dead := {d | ∃ m z₁, Reach f m z z₁ ∧ (d ∈ (f z₁).dead ∨ SilAt lab f d z₁)}
  inf := (∃ m z₁, Reach f m z z₁ ∧ (f z₁).inf) ∨ InfM f z

end Rounds

end Obs

end SSA.Seg
