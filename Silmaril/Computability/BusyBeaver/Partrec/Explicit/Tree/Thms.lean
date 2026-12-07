module

public import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Tree.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Partrec.ExplicitTree

/-! # Evaluation of explicit recursion with changing arguments -/

public section

namespace Silmaril.Computability.BusyBeaver.PartrecCode

open Nat.Partrec (Code)

/-- If `f q = comb q ((kids q).map f)`, every child has a smaller measure, and the supplied
codes implement the push and pop operations on encoded stacks, then `treeRec` computes `f`.
The arguments of the children are arbitrary numbers, so every parameter may change. -/
theorem treeRec_eval {expand combine : Code} {kids : Nat → List Nat}
    {comb : Nat → List Nat → Nat} {f m : Nat → Nat}
    (hf : ∀ q, f q = comb q ((kids q).map f)) (hm : ∀ q, ∀ c ∈ kids q, m c < m q)
    (hexp : ∀ q w, expand.eval (Nat.pair q (encList w)) =
      Part.some (encList (treeExpand kids q w)))
    (hcomb : ∀ q v, combine.eval (Nat.pair q (encList v)) =
      Part.some (encList (treeCombine kids comb q v)))
    (q : Nat) : (treeRec expand combine).eval q = Part.some (f q) :=
  Proofs.Computability.BusyBeaver.PartrecCode.treeRec_eval hf hm hexp hcomb q

end Silmaril.Computability.BusyBeaver.PartrecCode
