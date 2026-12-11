module

public import Silmaril.Logic.Lem.Recursion.Iteration.Group
public import Silmaril.Logic.Lem.Recursion.Iteration.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Iteration.Group

/-! # Finite demand, least partial results and the installed total interpretation -/

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core
variable {I : TypeModel} {n : Nat} {F : Fragment} {d a : Ty n}
  (p : Kernel F d a) (M : Model F) (δ : TyEnv n) (dm : Val δ d) (f : Val δ (endo a)) (x y : Val δ a)

/-- Budget zero still requires one successful test to justify a partial result. -/
theorem Kernel.depth (j : Nat) :
    p.group.eval (M.sum Data.model) δ (j+1) (callKey dm f x) =
      if (p.loop M δ dm f).hit x j then some ((p.loop M δ dm f).bounded j x) else none :=
  Proofs.depth p M δ dm f x j

theorem Kernel.trace :
    y ∈ p.group.denote (M.sum Data.model) δ (callKey dm f x) ↔ (p.loop M δ dm f).Trace x y :=
  Proofs.trace p M δ dm f x y

theorem Kernel.domain :
    (p.group.denote (M.sum Data.model) δ (callKey dm f x)).Dom ↔ (p.loop M δ dm f).Domain x :=
  Part.dom_iff_mem.trans (exists_congr (p.trace M δ dm f x))

theorem Kernel.completion (q : ForallNat) :
    p.solution M δ dm .unbounded q f x =
      p.group.complete (M.sum Data.model) δ ((sig d a).uniform (fun b => (b.denote δ).point)) (callKey dm f x) :=
  Proofs.completion p M δ dm f x q

end Silmaril.Logic.Lem.Recursion.Iteration
