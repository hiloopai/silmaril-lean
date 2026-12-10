module

public import Silmaril.Calculi.Forth.Thms
public import Mathlib.Order.Bounds.Basic

/-! # Partial implementations of a deterministic specification -/

@[expose] public section

namespace Silmaril.Calculi.Forth

variable {X Y : Type}

/-- A deterministic specification may have no answer on some inputs. -/
structure Spec (X Y : Type) where
  accepts : X → Y → Prop
  unique : ∀ {x y z}, accepts x y → accepts x z → y = z

/-- An extensional implementation. All refusals, including resource errors,
are observed as `none`. A returned answer must satisfy the specification. -/
structure Implementation (S : Spec X Y) where
  run : X → Option Y
  sound : ∀ {x y}, run x = some y → S.accepts x y

namespace Implementation

variable {S : Spec X Y}

def Extends (j i : Implementation S) : Prop :=
  ∀ x y, i.run x = some y → j.run x = some y

def refuse (S : Spec X Y) : Implementation S where
  run _ := none
  sound h := by cases h

/-- Try the second implementation only when the first refuses. -/
def join (i j : Implementation S) : Implementation S where
  run x := (i.run x).orElse fun _ => j.run x
  sound {x y} h := by
    cases e : i.run x
    · exact j.sound (by simpa [e] using h)
    · exact i.sound (by simpa [e] using h)

/-- Answer only when both implementations answer. -/
def meet (i j : Implementation S) : Implementation S where
  run x := (i.run x).bind fun _ => j.run x
  sound h := by
    obtain ⟨_, _, hj⟩ := Option.bind_eq_some_iff.mp h
    exact j.sound hj

/-- Maximal partial function. Testing for existence of an answer is noncomputable. -/
noncomputable def full (S : Spec X Y) : Implementation S := by
  classical
  exact {
    run := fun x => if h : ∃ y, S.accepts x y then some h.choose else none
    sound := by
      intro x y h
      split at h
      · rename_i e; exact Option.some.inj h ▸ e.choose_spec
      · cases h }

/-- Every specified answer is returned by all sufficiently large budgets. -/
def EventuallyComplete (f : Nat → Implementation S) : Prop :=
  ∀ x y, S.accepts x y → ∃ n, ∀ m ≥ n, (f m).run x = some y

end Implementation

variable {A N P : Type}

/-- Only successful evaluation specifies an answer in this observation model. -/
def Machine.spec (M : Machine A N P) : Spec (State A N P) (List A) where
  accepts c s := Eval M c (.ok s)
  unique h g := Except.ok.inj (h.deterministic g)

/-- Forget whether the interpreter refused due to a fault or a timeout. -/
def Machine.approx (M : Machine A N P) (n : Nat) : Implementation M.spec where
  run c := (M.run n c).bind Except.toOption
  sound h := by
    obtain ⟨r, hr, hs⟩ := Option.bind_eq_some_iff.mp h
    cases r <;> cases hs
    exact run_sound hr

end Silmaril.Calculi.Forth
