module

import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.RA.Thms

/-! A synchronized mixed-width litmus using actual typed commands. -/

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Protocol

open V2.X86 Silmaril.X86.MemoryModel.Tso

private abbrev Script := List (Nat × (extended Nat).Cmd)

private def graph : Control.Program (extended Nat) Nat Script where
  silent _ _ _ := False
  issue p t c _ p' := p = (t, c) :: p'

private def script : Script :=
  [(0, .inl (.write 2 0 ⟨writeAcc, 7, ()⟩ (fun _ => 2) Fin.elim0)),
   (0, .inr (.spawn 1)), (1, .inl (.read 1 0 ⟨readAcc, 8, ()⟩))]

private def start : World Nat := initial (· == 0)
private def live : World Nat := { start with status := Function.update start.status 1 .active }

private def word (b : Byte) : List (Action Nat) :=
  [.mem (.store 0 7 [2, 2]), .sync 0 (.spawn 1), .mem (.load 1 8 [b])]

private theorem offers_read (b : UInt8) :
    Visible.Runs (schedule graph) (script, start) (word b.toBitVec) ([], live) := by
  let ticks : List (Control.Tick Nat (Action Nat)) :=
    [.effect 0 (.mem (.store 0 7 [2, 2])), .effect 0 (.sync 0 (.spawn 1)),
     .effect 1 (.mem (.load 1 8 [b.toBitVec]))]
  refine ⟨ticks, ?_, rfl⟩
  refine .stepL (s2 := (script.tail, start)) ⟨⟨.inl _, _, rfl, rfl, rfl,
    .store 2 ⟨writeAcc, 7, ()⟩ rfl (fun _ => 2) Fin.elim0⟩, trivial⟩ ?_
  refine .stepL (s2 := (script.tail.tail, live)) ⟨⟨.inr (.spawn 1), (), rfl, rfl, rfl⟩, trivial⟩ ?_
  exact .stepL (s2 := ([], live)) ⟨⟨.inl _, _, rfl, rfl, rfl,
    .load 1 ⟨readAcc, 8, ()⟩ rfl ⟨fun _ => b, Fin.elim0⟩⟩, trivial⟩ .refl

example : RARuns graph (script, start) ([], live) Litmus.zeroMem (word 2)
    (writeMem Litmus.zeroMem 7 [2, 2]) :=
  of_sc (offers_read 2) (.cons (.store ..) (.cons rfl (.cons (.load _ _ _ _ rfl) (.nil _))))

example (u : Mem) : ¬ RARuns graph (script, start) ([], live) Litmus.zeroMem (word 0) u := by
  rintro ⟨_, s, run, _⟩
  have sc := ra_replay run (by decide)
  cases sc with
  | cons write rest =>
    cases write
    cases rest with
    | cons spawn rest =>
      cases spawn
      cases rest with
      | cons read _ => cases read with | load _ _ _ hr => contradiction

-- The history intentionally omits a store outside the plain data region.
private def reserved : RAState Nat :=
  RAState.embed (RA.store (RA.initial Litmus.zeroMem) 0 0 [1] 1)

example : ¬ Tracks [] reserved 0 := by
  rintro (zero | ⟨_, impossible, _⟩)
  · contradiction
  · cases impossible

-- A two-byte ordinary access at the start of the data region still replays.
example :
    let e : XEvent Nat := .store 1 8 [2, 2]
    let b := RA.store reserved.bytes 1 8 [2, 2] 2
    SCStep (RA.finalMem reserved.bytes) e (RA.finalMem b) ∧
      ∀ x, 8 ≤ x → Tracks (record [] (.mem e)) { reserved with bytes := b } x := by
  intro e b
  have tracks (x : Nat) (hx : 8 ≤ x) : Tracks [] reserved x := by
    left
    have out : ¬ RA.InSpan 0 1 x := by unfold RA.InSpan; omega
    simp [reserved, RAState.embed, RA.store, RA.initial, RA.advance, out]
  refine mem_step tracks (fun _ hx => hx.1) ?_ rfl
  exact .store _ _ _ _ _ (by decide) rfl (fun _ _ => Nat.zero_lt_succ _)

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Protocol
