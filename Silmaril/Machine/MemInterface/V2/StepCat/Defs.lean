module

public import Silmaril.Machine.MemInterface.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic

/-!
# Category of deterministic concrete step models

For a fixed interface `I : Interface`, a **deterministic concrete step model**
is a type of states together with a pure, total step function that, given a
state and a command, returns the reply and the successor state.

A morphism `M ⟶ N` is a **state map** `fn : M.State → N.State` that commutes
with the step function: for every state `s` and command `c`,
- the reply is preserved: `(N.step (fn s) c).1 = (M.step s c).1`, and
- the successor is preserved: `fn (M.step s c).2 = (N.step (fn s) c).2`.

Equivalently, `N.step (fn s) c = Prod.map id fn (M.step s c)`.

## Notes on the choice of morphisms

Requiring `fn` to commute with the step function means `fn` is a simulation:
it witnesses that every `N`-execution starting from `fn s` mirrors the
`M`-execution starting from `s`, reply for reply and state for state.

Arbitrary state maps are **not** in general monad morphisms between the
`StateM` interpretations of `M` and `N` (the latter live in different monad
stacks); see `StepCat.StateM` for the weaker preservation statement that is
appropriate.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.StepCat

open CategoryTheory MemInterface

/-! ## Step model -/

/-- A deterministic concrete step model for interface `I`.

An object of `StepCat I` is a type of states and a pure total step function. -/
structure StepModel (I : Interface.{0, 0}) : Type 1 where
  /-- The state type. -/
  State : Type
  /-- The step function: given a state and a command, returns the reply and
  the successor state. -/
  step  : State → (c : I.Cmd) → I.Reply c × State

/-! ## Morphisms -/

/-- A morphism `M ⟶ N` in `StepCat I` is a state map `fn` satisfying the
step-preservation equation `N.step (fn s) c = Prod.map id fn (M.step s c)`. -/
structure StepHom {I : Interface} (M N : StepModel I) : Type where
  /-- The underlying state map. -/
  fn   : M.State → N.State
  /-- Step preservation: applying `fn` to a state and then stepping in `N`
  is the same as stepping in `M` and then applying `fn` to the successor,
  while the reply is identical. -/
  comm : ∀ (s : M.State) (c : I.Cmd),
           N.step (fn s) c = Prod.map id fn (M.step s c)

namespace StepHom

/-- Extensionality for step morphisms. -/
theorem ext {I : Interface} {M N : StepModel I} {f g : StepHom M N}
    (h : f.fn = g.fn) : f = g := by
  obtain ⟨fn_f, comm_f⟩ := f
  obtain ⟨fn_g, comm_g⟩ := g
  dsimp only at h
  subst h
  have hcomm : comm_f = comm_g := proof_irrel _ _
  subst hcomm
  rfl

/-- The reply component of the step-preservation equation. -/
theorem reply_comm {I : Interface} {M N : StepModel I} (f : StepHom M N)
    (s : M.State) (c : I.Cmd) :
    (N.step (f.fn s) c).1 = (M.step s c).1 := by
  have := congr_arg Prod.fst (f.comm s c)
  simp [Prod.map] at this
  exact this

/-- The successor component of the step-preservation equation. -/
theorem succ_comm {I : Interface} {M N : StepModel I} (f : StepHom M N)
    (s : M.State) (c : I.Cmd) :
    f.fn (M.step s c).2 = (N.step (f.fn s) c).2 := by
  have := congr_arg Prod.snd (f.comm s c)
  simp [Prod.map] at this
  exact this.symm

end StepHom

/-! ## Category instance -/

/-- The category of deterministic concrete step models for interface `I`.

- **Objects**: `StepModel I`
- **Morphisms**: state maps commuting with the step function
- **Identity**: the identity state map
- **Composition**: function composition of state maps
-/
instance instCategory (I : Interface) : Category.{0, 1} (StepModel I) where
  Hom M N := StepHom M N
  id  M   := ⟨id, fun _ _ => by simp [Prod.map]⟩
  comp f g := ⟨g.fn ∘ f.fn, fun s c => by
    simp only [Function.comp, Prod.map]
    rw [g.comm (f.fn s) c, f.comm s c]
    simp [Prod.map]⟩
  id_comp _ := StepHom.ext rfl
  comp_id _ := StepHom.ext rfl
  assoc _ _ _ := StepHom.ext rfl

/-! ## StateM handler -/

/-- Extract a `StateM`-based perform handler from a step model: each command
is interpreted as a state action that runs the step function and returns the
reply, threading the state through. -/
def StepModel.toStateM {I : Interface} (M : StepModel I) :
    (c : I.Cmd) → StateM M.State (I.Reply c) :=
  fun c s => M.step s c

end Silmaril.Machine.MemInterface.V2.StepCat
