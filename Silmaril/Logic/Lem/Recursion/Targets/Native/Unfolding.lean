module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Thms
public import Silmaril.Logic.Lem.Recursion.Targets.Native.Arms
public import Silmaril.Logic.Lem.Recursion.Signed.Thms
public import Silmaril.Logic.Lem.Recursion.Ranked.Guard
import Silmaril.Proofs.Logic.Lem.Recursion.Targets.Native.Unfolding

/-! # Unique native solutions for signed powers and ranked tail calls -/

public section
namespace Silmaril.Logic.Lem.Recursion
open Core
variable {F : Fragment} {D : TypeModel} {M : Model F}

/-- The argument to the lambda is the recursive binder of the checked body. -/
theorem Signed.Program.determines {a i : Ty 0} {h : @Signed.V D i = Int}
    {p : Signed.Program F a} {u : Signed.Body F a i} (ok : p.Validates M h u) (δ : TyEnv 0) :
    Native.Determines (.lam u) M δ (p.table M h _ .fresh δ) := by
  have eq : δ = Fin.elim0 := funext fun i => i.elim0
  subst δ
  exact p.solves_iff ok

namespace Ranked.Arms
variable {n : Nat} {a c b : Ty n} (e : Arms F a c b)
  {data : Hom Data.fragment F} (std : M.reduct data = Data.model) (δ : TyEnv n)

include std in
theorem operator_value (f : Val δ (.arr a (.arr c b))) (x : Val δ a) (y : Val δ c) :
    (e.operator data).value M δ f x y =
      if e.stops M δ x then e.answer M δ x y else f (e.key M δ x) (e.accum M δ x y) :=
  Native.Proofs.operator_value e std δ f x y

include std in
/-- Termination is required only at the assignment being tested. -/
theorem determines (all : e.group.Total M δ) {v : Val δ (.arr a (.arr c b))} (sol : e.Equation M δ v) :
    Native.Determines (e.operator data) M δ v :=
  Native.Proofs.determines e std δ all sol

include std in
theorem determines_solution (all : e.group.Total M δ) :
    Native.Determines (e.operator data) M δ (fun x => e.group.solution M δ all ⟨0, x⟩) :=
  e.determines std δ all ((e.solves_iff M δ _).mp all.solves)

include std in
theorem determines_loop (r : e.Rank M δ) (stop : r.AtZero) :
    Native.Determines (e.operator data) M δ (r.loop stop) :=
  e.determines std δ (e.group.total_of_decreases M δ r.order.wf r.checked) (r.loop_eq stop)

end Ranked.Arms
end Silmaril.Logic.Lem.Recursion
