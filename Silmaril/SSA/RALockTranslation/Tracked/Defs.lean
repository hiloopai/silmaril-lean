module

public import Silmaril.SSA.RALockTranslation.Retired.Thms
public import Silmaril.SSA.RetainedNames.Thms
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/-! Transfer from Neel Krishnaswami's local §8.8 reading with retained
knowledge. See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t D K : Finset A}

/-- The pinned known-name machine over the ordinary heap, with unit lock replies. -/
noncomputable abbrev tracked (A : Type) [DecidableEq A] [Infinite A] := (heapMachine A).withKnown One

/-- Heap actions and the known-name take and give operations. -/
abbrev trackedSig (A : Type) [DecidableEq A] := knownSig A (heapSig A) One (Heap A)

/-- Include an ordinary heap action in the known-name signature. -/
def trackedAct (a : (heapSig A).Act) : (trackedSig A).Act := ⟨.inl a.kind, a.arg⟩

/-- A whole heap tree, read under the known-name discipline. -/
noncomputable def trackedBody (c : Tree (heapSig A).R X) : Tree (trackedSig A).R X :=
  Tree.mapSig (R := (heapSig A).R) trackedAct (fun _ => Equiv.refl _) c

/-- Give the heap back, remembering its names in the thread state. -/
noncomputable def trackedGive (F : Fam A Unit (Heap A)) (x : X) : Tree (trackedSig A).R X :=
  Tree.node (⟨.inr (.give ()), F⟩ : (trackedSig A).Act) fun _ => Tree.ret x

/-- The §8.8 reading of the same bracketed source section. -/
noncomputable def trackedSection (F : Fam A Unit (Heap A)) (c : Tree (heapSig A).R X) :
    Tree (trackedSig A).R X :=
  Tree.node (⟨.inr (.take ()), F⟩ : (trackedSig A).Act) fun _ => (trackedBody c).bind (trackedGive F)

/-- Heaps the thread can accept up to fresh renaming. D bounds its
code, private heap and post. K contains previously known names. -/
def incoming (F : Fam A Unit (Heap A)) (D K : Finset A) : Set (Heap A) :=
  {k | k ∈ F.sat () ∧ Disjoint (supp k \ (K ∪ supp F)) D}

end SSA.RALockTranslation
