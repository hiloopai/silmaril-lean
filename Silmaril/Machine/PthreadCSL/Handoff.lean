module

public import Silmaril.Machine.PthreadCSL.Projection
import Silmaril.Proofs.Machine.PthreadCSL.Handoff

/-! # Handoff through parking and visibility on retry -/

public section

namespace Silmaril.Machine.PthreadCSL

open MemInterface.V2.Sail AtomicWord.WithFutex
open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word readWord)

variable {T : Type} [DecidableEq T] {a : Addr} {m : Mem}
  {t u : T} {s b c d f : Waiting T} {e g : AtomicWord.Event T} {old : Word}

/-- Any projected ownership edge admits the CSL exchange at the same key.
This identifies the resource transfer independently of the visibility backend. -/
theorem transfer_exchange {w w' : Mutex.Owners T} {r : Request} {k : Nat}
    (h : Mutex.Transfer w (t, r.op k) w') (R : Silmaril.Logic.Separation.Resource)
    (L F : Set R.carrier) :
    R.sep (R.sep (before R L r) F) (bank R k L ((), ⟨w, ()⟩)) =
      R.sep (R.sep (after R L r .ok) F) (bank R k L ((), ⟨w', ()⟩)) :=
  Proofs.transfer_exchange h R L F

theorem parking_preserves (h : Relation.ReflTransGen parking b c) : c.1 = b.1 :=
  Proofs.parking_preserves h

/-- A successful slow-path retry imports the release view even across
arbitrarily many futex calls. A subsequent load sees the released bytes. -/
theorem retry_visible {req : MemInterface.V2.X86.x86Interface.Cmd}
    {r : MemInterface.V2.X86.x86Interface.Reply req} {p : Nat} {bs : List Byte}
    (rel : (raModel T).extra t (.inl (AtomicWord.unlock a)) old (.inl e) s b)
    (wait : Relation.ReflTransGen parking b c)
    (take : (raModel T).extra u (.inl (AtomicWord.contend a)) (0 : Word) (.inl g) c d)
    (apart : ∀ x, RA.InSpan p bs.length x → ¬ RA.InSpan a.val 4 x)
    (seen : ∀ x, RA.InSpan p bs.length x → s.1.latest x ≤ s.1.view t x)
    (load : (raModel T).base.handle u req r (.load u p bs) d f) :
    (∀ x, s.1.view t x ≤ d.1.view u x) ∧ readMem (RA.finalMem s.1) p bs.length = some bs :=
  Proofs.retry_visible rel wait take apart seen load

/-- The eight-tick contended schedule has exactly three transfers. -/
theorem handoff_history (a : Addr) :
    (schedule a).flatMap emit =
      [.inr (false, .lock a.val), .inr (false, .unlock a.val), .inr (true, .lock a.val)] :=
  Proofs.handoff_history a

/-- A reachable handoff with a byte frame for an arbitrary initial heap. -/
theorem contended (free : readWord m a = some 0) :
    ∃ n, Handoff (AtomicWord.scModel Bool) id a m n ∧ readWord n a = some 2 ∧
      Projects a m (schedule a) (pcs .done .held) n :=
  Proofs.contended free

end Silmaril.Machine.PthreadCSL
