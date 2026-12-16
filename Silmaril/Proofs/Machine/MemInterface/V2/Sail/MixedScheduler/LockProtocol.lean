module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.LockWord

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open Silmaril.Memory.Execution (append)

private theorem takes (k : Nat) (e : XEvent Nat) :
    Execution Transfer (deposit k) (critical k e) (deposit k) := by
  let held : Rights := fun _ => .thread e.thread
  have take : Transfer (deposit k) (.sync e.thread (.acquire k)) held := fun _ => .inr rfl
  exact .cons take (.cons ⟨rfl, fun _ _ => rfl⟩ (.cons (fun _ => .inr rfl) (.nil _)))

theorem word_permissions (k j : Nat) (first : Bool) :
    Execution Transfer (deposit k) (word k j first) (deposit k) := by
  have mid : Execution Transfer (deposit k) (sections k j first) (deposit k) := by
    cases first <;> exact append (takes _ _) (takes _ _)
  have stay (t : Nat) (op : Sync Nat) : Transfer (deposit k) (.sync t op) (deposit k) :=
    fun _ => .inl rfl
  exact .cons (stay _ _) (append mid (.cons (stay _ _) (.cons (stay _ _) (.nil _))))

private theorem mutex {w : Protocol.World Nat} (k : Nat) (e : XEvent Nat)
    (live : w.status e.thread = .active) (free : w.owner k = none)
    (addr : SchedulerRA.addressable e) : Execution Ready w (critical k e) w := by
  let v := {w with owner := Function.update w.owner k (some e.thread)}
  have take : Ready w (.sync e.thread (.acquire k)) v := by simp [Ready, Protocol.next, live, free, v]
  have give : Ready v (.sync e.thread (.release k)) w := by
    simp [Ready, Protocol.next, live, v, ← free]
  exact .cons take (.cons ⟨live, addr, rfl⟩ (.cons give (.nil _)))

theorem word_lifecycle (k j : Nat) (first : Bool) (fresh : j ≠ 0) :
    ∃ y, Execution Ready parent (word k j first) y ∧ y.status 0 = .active ∧ y.status j = .joined := by
  let w := {parent with status := Function.update parent.status j .active}
  let x := {w with status := Function.update w.status j .finished}
  let y := {x with status := Function.update x.status j .joined}
  have spawn : Ready parent (.sync 0 (.spawn j)) w := by
    simp [Ready, Protocol.next, parent, Protocol.initial, w, fresh]
  have hm : w.status 0 = .active := by simp [w, fresh.symm, parent, Protocol.initial]
  have hc : w.status j = .active := by simp [w]
  have rd (b : Byte) := mutex (w := w) k (.load 0 1 [b]) hm rfl ⟨1, rfl⟩
  have wr := mutex (w := w) k (.store j 1 [1]) hc rfl ⟨1, rfl⟩
  have mid : Execution Ready w (sections k j first) w := by
    cases first
    · exact append (rd 0) wr
    · exact append wr (rd 1)
  have finish : Ready w (.sync j .finish) x := by simp [Ready, Protocol.next, x, hc]
  have join : Ready x (.sync 0 (.join j)) y := by simp [Ready, Protocol.next, x, y, fresh.symm, hm]
  exact ⟨y, .cons spawn (append mid (.cons finish (.cons join (.nil _)))),
    by simp [y, x, fresh.symm, hm], by simp [y]⟩

private theorem serial {m u : Mem} {e : XEvent Nat} (k : Nat) (h : SCStep m e u) :
    Execution Protocol.step m (critical k e) u :=
  .cons rfl (.cons h (.cons rfl (.nil _)))

theorem word_bytes (k j : Nat) (first : Bool) :
    Execution Protocol.step zeroByte (word k j first) oneByte := by
  have wr := serial k (SCStep.store zeroByte j 1 [1])
  have mid : Execution Protocol.step zeroByte (sections k j first) oneByte := by
    cases first
    · exact append (serial k (.load zeroByte 0 1 [0] rfl)) wr
    · exact append wr (serial k (.load oneByte 0 1 [1] rfl))
  exact .cons rfl (append mid (.cons rfl (.cons rfl (.nil _))))

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
