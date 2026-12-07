module

public import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Tree.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Partrec.ExplicitTree

/-! # Evaluation of explicit recursion with changing arguments -/

public section

namespace Silmaril.Computability.BusyBeaver.PartrecCode

open Nat.Partrec (Code)

theorem encList_decList (n : Nat) : encList (decList n) = n :=
  Proofs.Computability.BusyBeaver.PartrecCode.encList_decList n

@[simp] theorem decList_encList (l : List Nat) : decList (encList l) = l :=
  Proofs.Computability.BusyBeaver.PartrecCode.decList_encList l

theorem head_eval (x : Nat) : head.eval x = Part.some (x - 1).unpair.1 :=
  Proofs.Computability.BusyBeaver.PartrecCode.head_eval x

theorem tail_eval (x : Nat) : tail.eval x = Part.some (x - 1).unpair.2 :=
  Proofs.Computability.BusyBeaver.PartrecCode.tail_eval x

theorem cons_eval {ca cl : Code} {a l : Nat → Nat} (ha : ∀ x, ca.eval x = Part.some (a x))
    (hl : ∀ x, cl.eval x = Part.some (l x)) (x : Nat) :
    (cons ca cl).eval x = Part.some (Nat.pair (a x) (l x) + 1) :=
  Proofs.Computability.BusyBeaver.PartrecCode.cons_eval ha hl x

theorem listGet_eval (l : List Nat) (i : Nat) :
    listGet.eval (Nat.pair (encList l) i) = Part.some (Encodable.encode l[i]?) :=
  Proofs.Computability.BusyBeaver.PartrecCode.listGet_eval l i

theorem listMapSucc_eval' (n : Nat) :
    listMapSucc.eval n = Part.some (encList ((decList n).map Nat.succ)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.listMapSucc_eval' n

theorem listMapSucc_eval (l : List Nat) :
    listMapSucc.eval (encList l) = Part.some (encList (l.map Nat.succ)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.listMapSucc_eval l

/-- Left fold with a total step code over an encoded stack. -/
theorem listFold_eval {cs : Code} {g : Nat → Nat} (hg : ∀ x, cs.eval x = Part.some (g x))
    (l : List Nat) (acc : Nat) :
    (listFold cs).eval (Nat.pair (encList l) acc) =
      Part.some (l.foldl (fun a e => g (Nat.pair e a)) acc) :=
  Proofs.Computability.BusyBeaver.PartrecCode.listFold_eval hg l acc

theorem listReverse_eval' (y : Nat) :
    listReverse.eval y = Part.some (encList (decList y).reverse) :=
  Proofs.Computability.BusyBeaver.PartrecCode.listReverse_eval' y

theorem succRange_eval (n : Nat) :
    succRange.eval n = Part.some (encList ((List.range n).map Nat.succ)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.succRange_eval n

theorem range_eval (n : Nat) : range.eval n = Part.some (encList (List.range n)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.range_eval n

theorem listMap_eval {cf : Code} {f : Nat → Nat} (hf : ∀ x, cf.eval x = Part.some (f x))
    (l : List Nat) : (listMap cf).eval (encList l) = Part.some (encList (l.map f)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.listMap_eval hf l

theorem listLength_eval (l : List Nat) : listLength.eval (encList l) = Part.some l.length :=
  Proofs.Computability.BusyBeaver.PartrecCode.listLength_eval l

theorem listAppend_eval (a b : List Nat) :
    listAppend.eval (Nat.pair (encList a) (encList b)) = Part.some (encList (a ++ b)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.listAppend_eval a b

theorem listDrop_eval (l : List Nat) (i : Nat) :
    listDrop.eval (Nat.pair (encList l) i) = Part.some (encList (l.drop i)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.listDrop_eval l i

/-- One exactly when the stack has at least `k` entries and its first `k` entries are one. -/
theorem prefixOnes_eval (l : List Nat) (k : Nat) :
    prefixOnes.eval (Nat.pair (encList l) k) =
      Part.some (if k ≤ l.length ∧ ∀ e ∈ l.take k, e = 1 then 1 else 0) :=
  Proofs.Computability.BusyBeaver.PartrecCode.prefixOnes_eval l k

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
