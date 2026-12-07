module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonRest.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindTail

open ExactRf.Semantics (evalWith)

def ordinals : List Nat := Enumerator.bindTailSlots.map (93 + ·)

def literalOrdinals : List Nat := [101,114,116,129,131,144,154,160,161,168]

/-- Two typed receipts, one exact ordered occurrence. The same Boolean AST
can appear at more than one queue position; its identity is not a count. -/
def attached (s : Slice) (en : Enumerator.Capture) (it : Enumerator.Iteration)
    (i : Nat) (r : Enumerator.Referent) (q : Slot) : Bool :=
  q.index == i && q.role == "bind-let" && q.within == i - 93 &&
  en.slots[i]? == some ⟨i,"bind-let",i-93,r.identity⟩ && it.beforeBlock[i]? == some r.identity &&
  SameTerm s en.ast q.term r.term && (!literalOrdinals.contains i ||
    ExactRf.matchesTree en.ast 2 r.term (ExactRf.b "true" "true" []))

def check (a : Algebra) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) : Bool :=
  Enumerator.check en && unique p.scalar && p.scalar.ast.functionKey == 484 && en.ast.functionKey == 484 &&
  p.scalar.iteration == 0 && en.iterations[0]? == some it && it.ordinal == 0 &&
  en.bindTail.length == 26 && ordinals.length == 26 &&
  (ordinals.zip en.bindTail).all fun (i,r) => (atSlot p.scalar i).any fun q =>
    attached p.scalar en it i r q && evalWith a en.ast 56 r.term == some (.bool true) &&
    evalWith a p.scalar.ast 56 q.term == some (.bool true)

def excluded : List Nat := [170,171,176,177,1312,1313,1314]

def indexed (src : Inputs) (p : CommonWindow.Prior) (it : Enumerator.Iteration) : Bool :=
  let old := BindSupport.combinedOrdinals src p ++ BinaryPowers.ordinals ++ DependencyGrid.ordinals
  let all := old ++ TargetImpl.ordinals.filter (!old.contains ·) ++ CommonRest.ordinals ++ ordinals
  all.length == 1308 && all == all.eraseDups && all.all (· < it.beforeBlock.length) &&
    it.beforeBlock.length == 1315 && (List.range 1315).filter (!all.contains ·) == excluded

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

structure Holds (a : Algebra) (k : Skeleton.Certificate tc o first u es) (d : Dependencies.Capture)
    (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration) : Prop where
  previous : CommonRest.Holds a k d src p en it
  inventory : indexed src p it = true
  count : en.bindTail.length = 26 ∧ ordinals.length = 26
  added : ∀ ir ∈ ordinals.zip en.bindTail, ∃ q, atSlot p.scalar ir.1 = some q ∧
    attached p.scalar en it ir.1 ir.2 q = true ∧ evalWith a en.ast 56 ir.2.term = some (.bool true) ∧
    evalWith a p.scalar.ast 56 q.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindTail
