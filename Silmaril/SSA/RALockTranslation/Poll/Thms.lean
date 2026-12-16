module

public import Silmaril.SSA.RALockTranslation.Poll.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Poll

/-! Poll a protected cell in Neel Krishnaswami's §8.7 and §9.4(d)
machines. A held view crosses a back edge in the RA loop.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)]
  (g : Registry A L El) (i : L) (x τ : A)
  {ready : Val A → Bool} {Q : Set (Val A × Heap A)} {s t : Finset A}

/-- Every guarded heap supplies a readable value. Only the accepted
ones need satisfy the exit post. No assumption that a poll succeeds. -/
theorem poll_source (hr : FunSupports (↑s : Set A) ready) (hq : Supports (↑t : Set A) Q)
    (cell : ∀ h ∈ guard (g.inv i), ∃ v, h.val x = some v ∧ (ready v = true → (v, emp) ∈ Q)) :
    (heapThreads A).Triple (Tree.dagger (sourcePoll g i x ready) false) {emp} Q :=
  Proofs.poll_source g i x hr hq cell

/-- A syntactic compilation witness independent of the heap
contract. One back edge carries an outstanding view reservation. -/
theorem poll_plan (hr : FunSupports (↑s : Set A) ready) :
    Plan g τ false ∅ (fun _ => ∅) (Tree.dagger (sourcePoll g i x ready) false)
      (Tree.dagger (reservedPoll g i x τ ready) false) :=
  Proofs.poll_plan g i x τ hr

/-- The registered RA loop preserves the private view key and
restores its lock before testing the reply. -/
theorem poll_thread (hr : FunSupports (↑s : Set A) ready) (hq : Supports (↑t : Set A) Q)
    (cell : ∀ h ∈ guard (g.inv i), ∃ v, h.val x = some v ∧ (ready v = true → (v, emp) ∈ Q)) :
    (raLockM A (Val A) El).Thread (Registered g)
      (Tree.dagger (reservedPoll g i x τ ready) false) (pre τ {emp}) (post τ Q) :=
  Proofs.poll_thread g i x τ hr hq cell

end SSA.RALockTranslation
