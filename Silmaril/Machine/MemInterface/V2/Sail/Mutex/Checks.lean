module

import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Thms

/-! # Checked two-thread handoff with overlapping Sail requests -/

namespace Silmaril.Machine.MemInterface.V2.Sail.Mutex

open Silmaril.X86.MemoryModel.Tso
open V2.X86

private def wr : x86Interface.Cmd :=
  .write 2 0 ⟨writeAcc, 7#64, ()⟩ (fun _ => 1) Fin.elim0

private def rd : x86Interface.Cmd := .read 1 0 ⟨readAcc, 8#64, ()⟩
private def one : ReadResult 1 0 := ⟨fun _ => 1, Fin.elim0⟩

/-- One candidate schedule. Control accepts any successful load reply. -/
private inductive Issue : Nat → Nat → (c : interface.Cmd) → interface.Reply c → Nat → Prop
  | take : Issue 0 0 (.inr (.lock 4)) () 1
  | write : Issue 1 0 (.inl wr) (.ok ()) 2
  | give : Issue 2 0 (.inr (.unlock 4)) () 3
  | next : Issue 3 1 (.inr (.lock 4)) () 4
  | read (r : ReadResult 1 0) : Issue 4 1 (.inl rd) (.ok r) 5

private def client : Control.Program interface Nat Nat := ⟨fun _ _ _ => False, Issue⟩

private def handoff (v : Byte) : List (WordEvent Nat) :=
  [.inr (0, .lock 4), .inl (.store 0 7 [1, 1]), .inr (0, .unlock 4),
   .inr (1, .lock 4), .inl (.load 1 8 [v])]

private theorem guarded (v : Byte) : Protected 4 8 none (handoff v) := by
  simp [Protected, handoff, ownerAfter, XEvent.thread]

private theorem reply {v : Byte} {b : Option Byte}
    (h : Execution (ByteStep 8) (some 0) (handoff v) b) : v = 1 := by
  unfold handoff Execution at h
  repeat' cases_type Silmaril.Memory.Execution
  simp_all [ByteStep, RA.InSpan, entryByte]

example {v u} (h : Visible.Runs (client.run sc.handle sc.base.env)
    (0, scInitial Litmus.zeroMem) (handoff v) (5, u)) : v = 1 :=
  reply (sc_publication h (guarded v))

example {v u} (h : Visible.Runs (client.run tso.handle tso.base.env)
    (0, tsoInitial Litmus.zeroMem) (handoff v) (5, u)) : v = 1 :=
  reply (tso_publication h (guarded v))

example {v u} (h : Visible.Runs (client.run ra.handle ra.base.env)
    (0, raInitial Litmus.zeroMem) (handoff v) (5, u)) : v = 1 :=
  reply (ra_publication h (guarded v))

-- A complete witness on RA, starting with zero views and mapped zero bytes.
private def after (s : RA.State Nat × Locks Nat Views) (t : Nat) (op : Op)
    (owner : Option Nat) : RA.State Nat × Locks Nat Views :=
  let edge := op.sync.edge t
  let u := (raState s).transfer edge.1 edge.2
  (u.bytes, ⟨Function.update s.2.owner 4 owner, u.mutex⟩)

private def s0 := raInitial (T := Nat) Litmus.zeroMem
private def s1 := after s0 0 (.lock 4) (some 0)
private def s2 := (RA.store s1.1 0 7 [1, 1] 1, s1.2)
private def s3 := after s2 0 (.unlock 4) none
private def s4 := after s3 1 (.lock 4) (some 1)
private def s5 := (RA.load s4.1 1 8 [1] (fun _ => 1), s4.2)

private def L := client.run ra.handle ra.base.env

private theorem take : L.Tr (0, s0) (.effect 0 (.inr (0, .lock 4))) (1, s1) :=
  ⟨_, _, Issue.take, rfl, (lock_iff ..).mpr ⟨rfl, rfl⟩, rfl, rfl⟩

private theorem write : L.Tr (1, s1) (.effect 0 (.inl (.store 0 7 [1, 1]))) (2, s2) :=
  ⟨_, _, Issue.write, ⟨.store 2 _ rfl _ _, .store _ _ _ _ 1 (by decide) rfl
    (fun _ _ => Nat.zero_lt_one)⟩, rfl⟩

private theorem give : L.Tr (2, s2) (.effect 0 (.inr (0, .unlock 4))) (3, s3) :=
  ⟨_, _, Issue.give, rfl, (unlock_iff ..).mpr ⟨rfl, rfl⟩, rfl, rfl⟩

private theorem next : L.Tr (3, s3) (.effect 1 (.inr (1, .lock 4))) (4, s4) :=
  ⟨_, _, Issue.next, rfl, (lock_iff ..).mpr ⟨rfl, rfl⟩, rfl, rfl⟩

private theorem read : L.Tr (4, s4) (.effect 1 (.inl (.load 1 8 [1]))) (5, s5) := by
  refine ⟨_, _, Issue.read one, ⟨.load 1 _ rfl one, .load _ _ _ _ (fun _ => 1) rfl ?_⟩, rfl⟩
  intro x hx
  obtain rfl : x = 8 := by change 8 ≤ x ∧ x < 9 at hx; omega
  exact ⟨le_rfl, le_rfl⟩

example : Visible.Runs L (0, s0) (handoff 1) (5, s5) :=
  ⟨_, .stepL take (.stepL write (.stepL give (.stepL next (.stepL read .refl)))), rfl⟩

-- The acquire changes the underlying RA state even though it writes no bytes.
example : s3.1.view 1 8 = 0 ∧ s4.1.view 1 8 = 1 := ⟨rfl, rfl⟩

-- Contention, recursive acquisition and release by a non-owner.
example (w w' : Owners Nat) (h : w 4 = some 0) (t : Nat) : ¬ Transfer w (t, .lock 4) w' := by
  simp [h]

example (w w' : Owners Nat) (h : w 4 = some 0) : ¬ Transfer w (1, .unlock 4) w' := by
  simp [h]

example (s : XState Nat) (l : Locks Nat Unit) (u : XState Nat × Locks Nat Unit)
    (pending : s.buffer 0 ≠ []) :
    ¬ tso.extra 0 (.unlock 4) () (0, .unlock 4) (s, l) u :=
  fun h => pending h.2.2.1

-- Dropping the protocol events changes the conflict check.
example : RaceUB.clean .conflict [] ((handoff 1).map (Sum.elim RaceUB.Action.mem action)) = true :=
  by decide

example : RaceUB.clean .conflict []
    ((Extension.expand (fun _ => []) (handoff 1)).map RaceUB.Action.mem) = false := by decide

-- A release on one key does not order a later acquire on another.
example : RaceUB.clean .writesOnly []
    [.mem (.store 0 7 [1, 1]), action (0, .unlock 4), action (1, .lock 5),
     .mem (.store 1 8 [2])] = false := by decide

-- Restriction retains the state map of a non-identity extended simulation.
example : (forget Nat).map (scToTso (T := Nat)) = (scToTso (T := Nat)).base := rfl

example {Q : Type} (P : Control.Program x86Interface Nat Q)
    (a b : Q × XState Nat) (es : List (XEvent Nat)) :
    Visible.Runs ((P.map (Extension.inl x86Interface api)).run tso.handle tso.base.env)
      (a.1, a.2, free ()) (es.map Sum.inl) (b.1, b.2, free ()) ↔
      Visible.Runs (P.run Control.tso XFlush) a es b :=
  memory_only Control.tso XFlush tsoSync (free ()) P a b es

end Silmaril.Machine.MemInterface.V2.Sail.Mutex
