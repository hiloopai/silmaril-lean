module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Defs
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Ownership

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (PC Call)

variable {T : Type} {a : Futex.Addr} {m u : Mem}

theorem payload_put (w : Futex.Word) : payload a (AtomicWord.put m a w) = payload a m := by
  funext x
  unfold payload
  split
  · rfl
  · exact AtomicWord.put_frame _ _ _ _ (by omega)

theorem payload_update {i j : PC} {c : AtomicWord.Cmd} {old : Futex.Word}
    (call : Call a i (.inr (.inl c)) old j) (upd : AtomicWord.Update m c old u) :
    payload a u = payload a m := by
  rw [upd.2]
  cases call <;> exact payload_put _

theorem payload_sc {t : T} {c r e} (h : Control.sc t c r e m u)
    (sep : ∀ x, RaceUB.Covers e x → ¬ RA.InSpan a.val 4 x) :
    Control.sc t c r e (payload a m) (payload a u) := by
  obtain ⟨obs, ok⟩ := h
  refine ⟨obs, ?_⟩
  cases obs with
  | load n req stand reply =>
    obtain ⟨rfl, read⟩ := (Bridge.scHandler_read_ok _ _ _ stand ..).mp ok
    refine (Bridge.scHandler_read_ok _ _ _ stand ..).mpr ⟨rfl, ?_⟩
    refine (RA.read_congr ?_).trans read
    intro x hx
    have span : RaceUB.Covers (.load t req.address.toNat (Bridge.readResultToBytes n reply)) x := by
      simpa [RaceUB.Covers, RaceUB.span, Bridge.readResultToBytes_length] using hx
    exact ite_eq_right (sep x span)
  | store n req stand data tags =>
    rw [(Bridge.scHandler_write _ _ _ _ _ stand ..).mp ok]
    apply (Bridge.scHandler_write _ _ _ _ _ stand ..).mpr
    funext x
    by_cases hx : RA.InSpan a.val 4 x
    · have gap := (RA.entry_none req.address.toNat (Bridge.dataToBytes n data) x).mpr
        (fun hit => sep x hit hx)
      simp [payload, writeMem, gap, hx]
    · simp [payload, writeMem, hx]
  | fence =>
    exact (Bridge.scHandler_mfence ..).mpr (congrArg (payload a) ((Bridge.scHandler_mfence ..).mp ok))

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Proofs
