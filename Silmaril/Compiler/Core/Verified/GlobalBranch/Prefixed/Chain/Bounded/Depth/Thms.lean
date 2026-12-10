module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Depth.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.ReaderDepth

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded

open Core Core.Dynamics Continuation.Inline

theorem entered (d : Nat) (s : Stack) (a : Site) (t : Stack) :
    enter d s a = some t ↔ s.count a.name < a.limit d ∧
      t = a.name :: s ∧ t.count a.name = s.count a.name + 1 ∧ t.tail = s :=
  Proofs.entered d s a t

theorem plain_miss {n m : Nat} {b : Body} (h : plain n b = true) (le : n ≤ m) (label : Sym) :
    findLabel label m b = some none := Proofs.miss h le label

theorem plain_erased {n m : Nat} {b : Body} {raw : EE} (h : plain n b = true)
    (he : erase m b = some raw) : saves raw = [] := Proofs.erased h he

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded
