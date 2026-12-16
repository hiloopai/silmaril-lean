module

public import Silmaril.SSA.MorphismCompleteness.SilentUpdates
public import Silmaril.SSA.Conservativity.Uniformity

/-!
# A discrete counter for Neel Krishnaswami's C3

The machine is the one-state scheduler. Its only data sort has a
constant and successor. No action occurs in either test program.
This is a new test of the pinned rules. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Counter

open _root_.SSA Ref Nom
open scoped Conservativity.Uniformity

/-- Pure instructions of the test signature. -/
inductive Primitive | zero | succ

abbrev sig : Sig where
  Base := Unit
  POp := Primitive
  EOp := Unit
  psrc p := match p with | .zero => .unit | .succ => .base ()
  ptrg _ := .base ()
  esrc _ := .unit
  etrg _ := .sum .unit .unit

/-- Counter values are discrete. Names themselves are permuted. -/
structure Value where
  num : ℕ

instance : Nominal ℕ Value := Nominal.discrete _ _

/-- A bare interpretation. In particular the map from names to values
is constant. This is no model of the standard heap signature. -/
noncomputable abbrev model : Model ℕ sig PUnit where
  base _ := Value
  pop p := match p with | .zero => fun _ => ⟨0⟩ | .succ => fun x => ⟨x.num + 1⟩
  pop_smul p := by cases p <;> intros <;> rfl
  mach := Conservativity.Uniformity.model.mach
  sched := Conservativity.Uniformity.model.sched
  loc := ()
  ofName _ := ⟨0⟩
  ofName_smul _ _ := rfl

noncomputable abbrev world : AssertionCompleteness.Interpretation sig := ⟨ℕ, PUnit, model⟩

/-- The only specification covers the scheduler. The equation table is empty. -/
noncomputable def specs : Specs model where
  sp _ :=
    { G := .unit
      pre _ _ := {SepAlg.emp}
      post _ _ _ := {SepAlg.emp}
      pre_smul _ _ _ _ _ := rfl
      post_smul _ _ _ _ _ _ := rfl }
  fresh _ := False
  ax _ _ _ _ := False

abbrev sort : sig.Ty := .base ()
def start : Tm sig .pure [] sort := Tm.pop (S := sig) .zero .unit
def next : Tm sig .pure [sort] sort := Tm.pop (S := sig) .succ (.var .z)

/-- A closed silent loop. In `model` it visits every counter value. -/
def growing : Reg sig [] .top := Grades.update next start
def stationary : Reg sig [] .top := Grades.loop .unit

/-- Size ignores sum tags and bounds both parts of a pair. -/
noncomputable def size : (A : sig.Ty) → model.ty A → ℕ
  | .base _, x => x.num
  | .unit, _ => 0
  | .zero, x => x.elim
  | .prod A B, x => max (size A x.1) (size B x.2)
  | .sum A _, .inl x => size A x
  | .sum _ B, .inr y => size B y

/-- A machine return from the only state. The binder is retained
existentially, even in this discrete interpretation. -/
def Returns {X : Type} [Nominal ℕ X] (c : model.T X) (x : X) : Prop :=
  ∃ B, model.M.Exits c .unit B x .unit

end Silmaril.SSA.MorphismCompleteness.Counter
