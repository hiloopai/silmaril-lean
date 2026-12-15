module

public import Silmaril.SSA.MemoryDialects.Separation.Defs
import Silmaril.Proofs.SSA.MemoryDialects.Separation

/-! # Separation logic for typed memory replies and FIFO ownership -/

public section
namespace Silmaril.SSA.MemoryDialects

variable {V R : Type}

theorem queue_frame {b : Buffered V} {t a : Nat} {q : Buffer V} {F : Pred (Buffer V)}
    (pre : b.queues ∈ sep (pointsTo t q) F) (v : V) :
    (b.enqueue t a v).queues ∈ sep (pointsTo t (q ++ [(a, v)])) F :=
  Proofs.SSA.MemoryDialects.queue_frame pre v

theorem pointsTo_exclusive (a : Nat) (v w : V) (h : Heap V) : h ∉ sep (pointsTo a v) (pointsTo a w) :=
  Proofs.SSA.MemoryDialects.exclusive a v w h

variable [DecidableEq V] {P : Pred V} {cmd : Request V R} {Q : R → Pred V}

theorem Triple.frame (triple : Triple P cmd Q) (F : Pred V) :
    Triple (sep P F) cmd (fun r => sep (Q r) F) :=
  Proofs.SSA.MemoryDialects.frame triple F

theorem triple_load (a : Nat) (v : V) :
    Triple (pointsTo a v) (.load a) (fun r => {h | r = v ∧ h ∈ pointsTo a v}) :=
  Proofs.SSA.MemoryDialects.load a v

theorem triple_store (a : Nat) (x v : V) :
    Triple (pointsTo a x) (.store a v) (fun _ => pointsTo a v) :=
  Proofs.SSA.MemoryDialects.store a x v

theorem triple_alloc (v : V) : Triple emp (.alloc v) (fun a => pointsTo a v) :=
  Proofs.SSA.MemoryDialects.alloc v

theorem triple_cas (a : Nat) (v x y : V) :
    Triple (pointsTo a v) (.cas a x y)
      (fun r => {h | r = decide (x = v) ∧ h ∈ pointsTo a (if r then y else v)}) :=
  Proofs.SSA.MemoryDialects.cas a v x y

theorem Triple.sc_sound {s : World V} {t : Nat} (triple : Triple P cmd Q) (pre : s.heap ∈ P)
    (live : (s.control.thread t).live) (room : cmd.room s.heap)
    (typed : ∀ r, (cmd.access r).accepts (s.control.atomic (cmd.address r))) :
    (∃ r s', SCStep s (cmd.event t r) s') ∧
      ∀ r s', SCStep s (cmd.event t r) s' → s'.heap ∈ Q r :=
  Proofs.SSA.MemoryDialects.sc_sound triple pre live room typed

theorem Triple.tso_sound {b : Buffered V} {t : Nat} (triple : Triple P cmd Q) (pre : b.view t ∈ P)
    (live : (b.shared.control.thread t).live) (room : cmd.room (b.view t))
    (typed : ∀ r, (cmd.access r).accepts (b.shared.control.atomic (cmd.address r)))
    (drain : cmd.drains → b.queue t = []) :
    (∃ r b', TSOStep b (cmd.event t r) b') ∧
      ∀ r b', TSOStep b (cmd.event t r) b' → b'.view t ∈ Q r :=
  Proofs.SSA.MemoryDialects.tso_sound triple pre live room typed drain

end Silmaril.SSA.MemoryDialects
