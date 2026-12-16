module

public import Silmaril.Machine.PthreadCSL.Projection

/-! # Handoff through parking and visibility on retry -/

public section

namespace Silmaril.Machine.PthreadCSL.Proofs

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
      R.sep (R.sep (after R L r .ok) F) (bank R k L ((), ⟨w', ()⟩)) := by
  exact exchange (vis := fun _ _ _ _ _ _ => True) (.ok ⟨rfl, h, trivial⟩) F

theorem parking_preserves (h : Relation.ReflTransGen parking b c) : c.1 = b.1 := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨_, _, _, _, g⟩ := step
    exact g.2.2.trans ih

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
    (∀ x, s.1.view t x ≤ d.1.view u x) ∧ readMem (RA.finalMem s.1) p bs.length = some bs := by
  have get : AtomicWord.ra u (AtomicWord.contend a) 0 g c.1 d.1 := take.2.1
  rw [parking_preserves wait] at get
  exact ⟨AtomicWord.ra_handoff (c := AtomicWord.contend a) rel.2.1 get rfl,
    AtomicWord.ra_load_visible (c := AtomicWord.contend a) rel.2.1 get rfl apart seen load.2.1⟩

/-- The eight-tick contended schedule has exactly three transfers. -/
theorem handoff_history (a : Addr) :
    (schedule a).flatMap emit =
      [.inr (false, .lock a.val), .inr (false, .unlock a.val), .inr (true, .lock a.val)] := by
  rfl

/-- A reachable handoff with a byte frame for an arbitrary initial heap. -/
theorem contended (free : readWord m a = some 0) :
    ∃ n, Handoff (AtomicWord.scModel Bool) id a m n ∧ readWord n a = some 2 ∧
      Projects a m (schedule a) (pcs .done .held) n := by
  obtain ⟨n, h, two⟩ := sc_handoff free
  have init : pcs .start .start = fun _ => .start := by funext t; cases t <;> rfl
  refine ⟨n, h, two, ?_⟩
  unfold Handoff at h
  rw [init] at h
  exact sc_projects h

end Silmaril.Machine.PthreadCSL.Proofs
