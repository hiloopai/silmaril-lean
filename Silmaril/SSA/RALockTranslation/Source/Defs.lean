module

public import Silmaril.SSA.RALockTranslation.Compose.Thms

/-! Elimination of a whole local heap critical section in Neel Krishnaswami's
unrestricted take model (§8.7). See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t : Finset A}

/-- Original local reading of the heap with one lock sort and unit replies. -/
noncomputable abbrev heapThreads (A : Type) [DecidableEq A] [Infinite A] :=
  ((heapMachine A).withGhost One).withTake One

abbrev sourceSig (A : Type) [DecidableEq A] := threadSig A (heapSig A) One (Heap A)

/-- The final exhale of a source critical section. -/
noncomputable def release (F : Fam A Unit (Heap A)) (x : X) : Tree (sourceSig A).R X :=
  Tree.node (⟨.inl (.inr (.exhale ())), F⟩ : (sourceSig A).Act) fun _ => Tree.ret x

/-- Acquire before running the body, with no implicit release. -/
noncomputable def takeBefore (F : Fam A Unit (Heap A)) (b : Tree (sourceSig A).R X) :
    Tree (sourceSig A).R X :=
  Tree.node (⟨.inr (), F⟩ : (sourceSig A).Act) fun _ => b

/-- Bracket an arbitrary §8.7 thread body, including nested transfers. -/
noncomputable def bracket (F : Fam A Unit (Heap A)) (b : Tree (sourceSig A).R X) :
    Tree (sourceSig A).R X :=
  Tree.node (⟨.inr (), F⟩ : (sourceSig A).Act) fun _ => b.bind (release F)

/-- Ordinary heap code bracketed by the actual take and exhale actions of §8.7. -/
noncomputable def heapSection (F : Fam A Unit (Heap A)) (c : Tree (heapSig A).R X) :
    Tree (sourceSig A).R X :=
  Tree.node (⟨.inr (), F⟩ : (sourceSig A).Act) fun _ => (embed A (Heap A) One c).bind (release F)

/-- The heap family corresponding to a pinned RA invariant. -/
def heapFamily (I : HInv A (Val A)) : Fam A Unit (Heap A) where
  sat _ := guard I
  fs := ⟨I.s, fun π hπ _ => supports_guard I π hπ⟩

end SSA.RALockTranslation
