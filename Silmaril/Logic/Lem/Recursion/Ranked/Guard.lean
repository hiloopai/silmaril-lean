module

public import Silmaril.Logic.Lem.Recursion.Ranked.Thms

/-! # Execute an equivalent zero test in a ranked tail call -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Arms
open Core
variable {n : Nat} {F : Fragment} {a c b : Ty n} {D : TypeModel}
  {e : Arms F a c b} {M : Model F} {δ : TyEnv n} (r : e.Rank M δ)

def Rank.AtZero : Prop := ∀ x, e.stops M δ x = true ↔ r.size x = 0

/-- The rank replaces only the guard. The result, smaller key and
accumulator are evaluated by the original checked terms. -/
def Rank.loop (ok : r.AtZero) (x : Val δ a) (y : Val δ c) : Val δ b :=
  if r.size x = 0 then e.answer M δ x y else Rank.loop ok (e.key M δ x) (e.accum M δ x y)
termination_by r.size x
decreasing_by exact r.decreases _ (Bool.eq_false_iff.mpr (mt (ok x).mp ‹_›))

theorem Rank.loop_eq (ok : r.AtZero) : e.Equation M δ (r.loop ok) := by
  intro x y
  rw [Rank.loop]
  simp only [ok x]

variable (rs : ∀ δ, e.Rank M δ)

def zeroTable (ok : ∀ δ, (rs δ).AtZero) : Model (sig a c b).fragment
  | _, .fn _, δ => (rs δ).loop (ok δ)

theorem zeroTable_eq (ok : ∀ δ, (rs δ).AtZero) :
    zeroTable rs ok = (e.expand M rs).reduct Hom.right :=
  congrArg (Model.reduct Hom.right)
    (e.unique M rs (M.sum (zeroTable rs ok)) rfl (fun δ => (rs δ).loop_eq (ok δ)))

end Silmaril.Logic.Lem.Recursion.Ranked.Arms
