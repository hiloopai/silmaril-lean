module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.RfWindow

open ExactRf.Semantics (Read readEvent evalWith)

/-- Use the entry in the ExactRF table, not a projected selector value. -/
def entry (rf : ExactRf.Capture) (r : Read) : Option MemoryAssertions.Assertion :=
  (rf.ast.groups.lookup "rf").bind (·.find? fun q => q.aid == (readEvent r).val)

def ordinal (r : Read) : Nat := 358 + r.val

def ordinals : List Nat := (List.finRange 2).map ordinal

/-- Match the whole typed root across the two tables and tie the memory
role and local slot to the actual iteration-0 pre-block occurrence. -/
def attached (rf : ExactRf.Capture) (s : Slice) (en : Enumerator.Capture) (it : Enumerator.Iteration)
    (r : Read) (p : MemoryAssertions.Assertion) : Bool :=
  p.genericSlot == 180 + r.val && p.queueSlot == 182 + r.val &&
  en.memory.start + p.queueSlot == ordinal r &&
  (atSlot s (ordinal r)).any (fun q =>
    q.role == "memory" && q.within == p.queueSlot && SameTerm s rf.ast q.term p.term &&
    (en.slots[ordinal r]?).any fun eq => eq.ordinal == ordinal r && eq.role == q.role &&
      eq.within == q.within && it.beforeBlock[ordinal r]? == some eq.root)

def check (v : ExactRf.Semantics.Valuation) (a : Algebra) (rf : ExactRf.Capture)
    (s : Slice) (en : Enumerator.Capture) (it : Enumerator.Iteration) : Bool :=
  rf.ast.functionKey == 484 && s.ast.functionKey == 484 && en.ast.functionKey == 484 &&
  s.iteration == 0 && it.ordinal == 0 && en.iterations[0]? == some it &&
  MemoryAssertions.tablesOk rf.ast && ExactRf.checkTrees rf && unique s && Enumerator.check en &&
  (List.finRange 2).all fun r => (entry rf r).any fun p =>
    attached rf s en it r p && compatible (ExactRf.Semantics.apply v) a rf.ast 40 p.term

/-- Both selected pre-block RF assertions denote true in the supplied algebra. -/
def Holds (a : Algebra) (rf : ExactRf.Capture) (s : Slice) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) : Prop :=
  ∀ r : Read, ∃ p, entry rf r = some p ∧ attached rf s en it r p = true ∧
    evalWith a rf.ast 40 p.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.RfWindow
