module

public import Silmaril.Logic.Lem.Recursion.Ranked.Check
public import Silmaril.Logic.Lem.Recursion.Signed.Terms

/-! # A changing accumulator before the ranked argument -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Accumulator
open Core Indreln.Binders
open Signed (V inputs type unfoldBody)

variable {F : Fragment} {a i : Ty 0} {D : TypeModel}

/-- The smaller key occupies the *last* argument. Neither the test
nor the key may depend on the recursive function or the accumulator. -/
structure Template (F : Fragment) (a i : Ty 0) where
  test : Term F (one i) .bool
  update : Term F (params i a) a
  next : Term F (one i) i
  result : Term F (params i a) a

def index (a i : Ty 0) : Ren (one i) (inputs a i) :=
  Fin.cases ⟨0, rfl⟩ (fun j => j.elim0)

def swap (a i : Ty 0) : Ren (params i a) (inputs a i) :=
  Fin.cases ⟨1, rfl⟩ (index a i)

variable (q : Template F a i) (g : Hom Data.fragment F)

def Template.term : Signed.Body F a i :=
  .lam (.lam (.app (.app (.app ((Data.cond a).map g) (rename (index a i) q.test))
    (.app (.app (.var 2) (rename (swap a i) q.update)) (rename (index a i) q.next)))
    (rename (swap a i) q.result)))

/-- The internal group calls on the false branch. Invert only the
test, retaining both argument expressions and the source return. -/
def Template.arms : Arms F i a a :=
  ⟨.app (.app (.app ((Data.cond .bool).map g) q.test) (.bool false)) (.bool true),
    q.result, q.next, q.update⟩

variable (M : Model F) (e : Arms F i a a) (r : ∀ δ, e.Rank M δ)

/-- Execute only the demanded branch. In particular the update and the
return need no executable interpretation to *check* a rank. -/
def run {α ι : Type} (stop : ι → Bool) (next : ι → ι) (update result : ι → α → α)
    (size : ι → Nat) (dec : ∀ x, stop x = false → size (next x) < size x) (y : α) (x : ι) : α :=
  if stop x then result x y else run stop next update result size dec (update x y) (next x)
termination_by size x
decreasing_by exact dec x (Bool.eq_false_iff.mpr ‹_›)

/-- Restore the declared order at every type assignment. -/
def table : Model (Spine.decl (type a i))
  | _, .fresh, δ => run (e.stops M δ) (e.key M δ) (e.accum M δ) (e.answer M δ) (r δ).size (r δ).decreases

/-- Compare the unfolding with the group on *all* candidates.
This also permits validation under a different interpretation of imports. -/
def Corresponds (u : Signed.Body F a i) : Prop :=
  ∀ (f : @V D (type a i)) y x, unfoldBody M u f y x =
    if e.stops M Fin.elim0 x then e.answer M Fin.elim0 x y
    else f (e.accum M Fin.elim0 x y) (e.key M Fin.elim0 x)

end Silmaril.Logic.Lem.Recursion.Ranked.Accumulator
