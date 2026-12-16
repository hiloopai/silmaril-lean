module

public import Silmaril.SSA.RALockTranslation.Key.Thms

/-! Separate acquire and release in Neel Krishnaswami's RA machine.
This Silmaril protocol reserves the designated lock view, keeping the
thread key throughout. See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] {El : Srt → Type}
  [∀ i, Nominal A (El i)] {i : Srt} {P G : Set (Heap A)} {t d : Finset A}

/-- Transfer histories from one current owner to another, keeping
both view keys. The fresh copy is consumed by join. -/
noncomputable def transfer (El : Srt → Type) [∀ i, Nominal A (El i)] (src dst : A) :
    Tree (raLockSig A (Val A) El).R Unit :=
  (memOp El (⟨.fork, src⟩ : (raSig A (Val A)).Act)).bind fun n => memOp El ⟨.join, (dst, n)⟩

/-- The designated lock view, with no histories assigned to it. -/
def reserve (l : A) : Set (WStore A (Val A)) := scA l (fun _ => none)

/-- Take the lock, merge its copied view into the caller, reserve its key. -/
noncomputable def borrow (f : Fam A (El i) (WStore A (Val A))) (l τ : A) :
    Tree (raLockSig A (Val A) El).R Unit :=
  (takeOp f).bind fun _ => transfer El l τ

/-- Merge the caller's copy into the reserved key and give back the lock. -/
noncomputable def returnLock (f : Fam A (El i) (WStore A (Val A))) (l τ : A) :
    Tree (raLockSig A (Val A) El).R (El i) :=
  (transfer El τ l).bind fun _ => exhaleOp f

end SSA.RALockTranslation
