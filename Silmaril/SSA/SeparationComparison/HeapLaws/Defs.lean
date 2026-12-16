module

public import Silmaril.SSA.RARawTriples.Thms
public import Silmaril.SSA.RAMovingFrame.Thms

/-! Heap trees for the six equations in Neel Krishnaswami's *ssa-v2*,
parallel §§9.3, 9.6. See `NOTICES/KrishnaswamiSSA`. The interpretation
is the existing `RARawTriples.lower`, including its treatment of free. -/

@[expose] public section
namespace SSA.SeparationComparison.HeapLaws

variable {A : Type}

/-- Read the cell and return its value. -/
noncomputable abbrev read (x : A) : Tree (heapSig A).R (Val A) :=
  Tree.op (⟨.read, x⟩ : (heapSig A).Act)

/-- Write and return the heap signature's acknowledgement. -/
noncomputable abbrev write (x : A) (v : Val A) : Tree (heapSig A).R Tick :=
  Tree.op (⟨.write, (x, v)⟩ : (heapSig A).Act)

/-- Delete the cell in the source heap. -/
noncomputable abbrev free (x : A) : Tree (heapSig A).R Tick :=
  Tree.op (⟨.free, x⟩ : (heapSig A).Act)

/-- Allocate and return the fresh name. -/
noncomputable abbrev alloc (v : Val A) : Tree (heapSig A).R A :=
  Tree.op (⟨.alloc, v⟩ : (heapSig A).Act)

/-- Overwrite a newly allocated cell and retain its name. -/
noncomputable def allocWrite (b v : Val A) : Tree (heapSig A).R A :=
  (alloc b).bind fun x => (write x v).bind fun _ => Tree.ret x

/-- Every readable message returns the advertised value and adds no information,
including at keys absent from the owned histories. -/
def ExactRead (x : A) (v : Val A) (U : RA.View A) (H : RA.Hist A (Val A)) : Prop :=
  ∀ t b P, U.ts x ≤ t → H.msg t = some (b, P) → b = v ∧ ∀ y, P.ts y ≤ U.ts y

end SSA.SeparationComparison.HeapLaws
