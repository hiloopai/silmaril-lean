module

public import Silmaril.SSA.RetainedNames.RoundTrip.Thms
public import Silmaril.SSA.Krishnaswami.Model.LockNames.Thms

/-! # Neel Krishnaswami's two-read example, in the known-name signature -/

@[expose] public section

namespace Silmaril.SSA.RetainedNames.TwoReads

open _root_.SSA Nom SepAlg Machine GhostHeap LockNames

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The lock guards `∃ a, l ↦ a ∗ a ↦ 0`. The pointer is hidden by the assertion. -/
def context (l : 𝔸) : Context 𝔸 (fun _ : Unit => Unit) (Heap 𝔸) where
  family _ := listFam l
  reply _ := ()
  single _ b _ _ := Subsingleton.elim b ()
  nameless _ := supp_unit ()

variable (𝔸) in
/-- Use the pinned heap machine with ghost actions, including its always-faulting action. -/
abbrev Sig := knownSig 𝔸 (GS 𝔸) (fun _ : Unit => Unit) (Heap 𝔸)

variable (𝔸) in
/-- The local machine, with one known-name component. -/
noncomputable abbrev reading := (HM 𝔸).withKnown (fun _ : Unit => Unit)

def acquire (l : 𝔸) : (Sig 𝔸).Act := ⟨.inr (.take ()), listFam l⟩
def release (l : 𝔸) : (Sig 𝔸).Act := ⟨.inr (.give ()), listFam l⟩
def read (l : 𝔸) : (Sig 𝔸).Act := ⟨.inl (.inl HKind.read), l⟩
def fail : (Sig 𝔸).Act := ⟨.inl (.inr (.exhale ())), botFam⟩

/-- Acquire, read and release twice. Fault if the two reads agree. -/
noncomputable def thread (l : 𝔸) : Tree (Sig 𝔸).R Unit :=
  twice (acquire l) (release l) (read l) fail

/-- The continuation after releasing the two cells. Only the value from the first read is kept. -/
noncomputable def rest (l a : 𝔸) : Tree (Sig 𝔸).R Unit :=
  twiceRest (acquire l) (release l) (read l) fail (Val.name a)

end Silmaril.SSA.RetainedNames.TwoReads
