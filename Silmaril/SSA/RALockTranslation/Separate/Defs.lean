module

public import Silmaril.SSA.RALockTranslation.Hold.Thms
public import Silmaril.SSA.RALockTranslation.Execution.Thms

/-! Independent semantic lock contracts for Neel Krishnaswami's
heap threads and their RA counterparts (§§8.7, 9.4(d)).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] {El : Srt → Type}
  [∀ i, Nominal A (El i)] [DecidableEq L] {P R : Set (Heap A)} {s t : Finset A}
  {F : Fam A Unit (Heap A)}

/-- Take the heap of a unit-reply family. -/
noncomputable def takeOnly (F : Fam A Unit (Heap A)) : Tree (sourceSig A).R Unit :=
  Tree.op (⟨.inr (), F⟩ : (sourceSig A).Act)

/-- Exhale the heap of a unit-reply family. -/
noncomputable def giveOnly (F : Fam A Unit (Heap A)) : Tree (sourceSig A).R Unit :=
  Tree.op (⟨.inl (.inr (.exhale ())), F⟩ : (sourceSig A).Act)

end SSA.RALockTranslation
