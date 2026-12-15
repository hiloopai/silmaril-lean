module

public import Mathlib.Logic.Relation

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Sys.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Systems with steps and moves (lab-assertions-monad.md 4.4, 4.6)

A pool beside an environment is a system: the pool takes steps, and the environment makes moves.
So is a tree beside an environment (`Par/Along.lean`).  What such a system shows does not depend on
what its states are.  It is here once.

* `Sys St`: steps, moves, and the states at `⊥`.  A move is marked or not.
* `Sys.Reach`: a finite run.  `Sys.SReach`: a finite run of steps.
* `Sys.Div s`: from `s` the system takes steps for ever, or comes by steps to a state at `⊥`.
* `Sys.Inf s`: from `s` the system has a run with infinitely many marked moves.
* `Sys.reach_of`, `Sys.div_of`, `Sys.inf_of`: what a relation between two systems must do for runs,
  divergence and infinite runs of the first to be had by the second.
* `Sys3 St`: a system whose steps are of two kinds, `a` and `b`.  `Sys3.joined`: both are steps.
  `Sys3.apart F`: a `b` is a move, which may be marked at the states in `F`.
* `Sys3.div_cases`: a divergence of `joined` is a divergence of `apart` after some steps, or a state
  at `⊥` of the second kind after some steps, or infinitely many `b`.
* `Sys3.inf_apart_of_infB`, `Sys3.div_of_inf_apart`: infinitely many `b`, as an infinite run of `apart`.
-/

@[expose] public section

namespace SSA

/-- A system: the steps of a pool, the moves of its environment, which are marked or not, and the
states with a thread at `⊥`. -/
structure Sys (St : Type*) where
  /-- a step of the pool -/
  step : St → St → Prop
  /-- a move of the environment; `true` if it is marked -/
  move : St → Bool → St → Prop
  /-- a thread is at `⊥` -/
  bot : St → Prop

namespace Sys

variable {St : Type*} (S : Sys St)

/-- A step or a move. -/
def tr (s s' : St) : Prop := S.step s s' ∨ ∃ b, S.move s b s'

/-- A finite run. -/
def Reach : St → St → Prop := Relation.ReflTransGen S.tr

/-- A finite run of steps. -/
def SReach : St → St → Prop := Relation.ReflTransGen S.step

/-- From `s` the system takes steps for ever, or comes by steps to a state at `⊥`. -/
def Div (s : St) : Prop :=
  ∃ I : St → Prop, I s ∧ ∀ s, I s → S.bot s ∨ ∃ s', S.step s s' ∧ I s'

/-- From `s` the system has a run with infinitely many marked moves. -/
def Inf (s : St) : Prop :=
  ∃ I : St → Prop, I s ∧ ∀ s, I s → ∃ s₁ s₂, S.Reach s s₁ ∧ S.move s₁ true s₂ ∧ I s₂

variable {S}

/-- A run in a relation is a run in a larger one. -/
theorem rtg_mono {r r' : St → St → Prop} (h : ∀ a b, r a b → r' a b) {a b : St}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen r' a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ ht ih => exact ih.tail (h _ _ ht)

theorem Reach.refl (s : St) : S.Reach s s := Relation.ReflTransGen.refl

theorem Reach.trans {s s' s'' : St} (h : S.Reach s s') (h' : S.Reach s' s'') : S.Reach s s'' :=
  Relation.ReflTransGen.trans h h'

theorem Reach.step {s s' : St} (h : S.step s s') : S.Reach s s' :=
  Relation.ReflTransGen.single (Or.inl h)

theorem Reach.move {s s' : St} {b : Bool} (h : S.move s b s') : S.Reach s s' :=
  Relation.ReflTransGen.single (Or.inr ⟨b, h⟩)

theorem SReach.reach {s s' : St} (h : S.SReach s s') : S.Reach s s' :=
  rtg_mono (fun _ _ h => Or.inl h) h

/-- A relation between two systems under which each step is a step, each move a move, marked if
the first is, and a state at `⊥` is one. -/
structure Sim {St' : Type*} (U : Sys St) (V : Sys St') (R : St → St' → Prop) : Prop where
  /-- a step is a step -/
  step : ∀ u v u', R u v → U.step u u' → ∃ v', V.step v v' ∧ R u' v'
  /-- a move is a move, marked if the first is -/
  move : ∀ u v b u', R u v → U.move u b u' →
    ∃ b' v', V.move v b' v' ∧ (b = true → b' = true) ∧ R u' v'
  /-- a state at `⊥` is one -/
  bot : ∀ u v, R u v → U.bot u → V.bot v

end Sys

/-! ## Steps of two kinds -/

/-- A system whose steps are of two kinds: `a`, of the threads that are looked at, and `b`, of the
threads beside them.  `m` is the moves of the environment of both. -/
structure Sys3 (St : Type*) where
  /-- a step of the first kind -/
  a : St → St → Prop
  /-- a step of the second kind -/
  b : St → St → Prop
  /-- a move -/
  m : St → Bool → St → Prop
  /-- a thread of the first kind is at `⊥` -/
  bot₁ : St → Prop
  /-- a thread of the second kind is at `⊥` -/
  bot₂ : St → Prop

namespace Sys3

variable {St : Type*} (W : Sys3 St)

/-- The two kinds of steps are steps. -/
def joined : Sys St where
  step s s' := W.a s s' ∨ W.b s s'
  move := W.m
  bot s := W.bot₁ s ∨ W.bot₂ s

/-- The steps of the second kind are moves.  Such a move may be marked at the states in `F`. -/
def apart (F : St → Prop) : Sys St where
  step := W.a
  move s acc s' := (W.b s s' ∧ (acc = true → F s)) ∨ W.m s acc s'
  bot := W.bot₁

/-- From `s` there are infinitely many steps of the second kind, with steps between them. -/
def InfB (s : St) : Prop :=
  ∃ I : St → Prop, I s ∧ ∀ s, I s → ∃ s₁ s₂, W.joined.SReach s s₁ ∧ W.b s₁ s₂ ∧ I s₂

end Sys3

end SSA
