module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.MemoryModel.Tso.Litmus (zeroMem)

private theorem writeTick : readers.schedule.Tr start (.effect 0 (.store 0 0 [1])) written :=
  ⟨_, _, ⟨Issue.write, fun _ ne => Function.update_of_ne ne ..⟩,
    .store 1 ⟨writeAcc, 0, ()⟩ rfl (fun _ => 1) Fin.elim0⟩

private theorem control : Visible.Runs readers.schedule start newThenOld finished := by
  let one : ReadResult 1 0 := ⟨fun _ => 1, Fin.elim0⟩
  let zero : ReadResult 1 0 := ⟨fun _ => 0, Fin.elim0⟩
  let mid := Function.update written 1 true
  have r1 : readers.schedule.Tr written (.effect 1 (.load 1 0 [1])) mid :=
    ⟨_, _, ⟨Issue.read 1 (.inl rfl) one, fun _ ne => Function.update_of_ne ne ..⟩,
      .load 1 ⟨readAcc, 0, ()⟩ rfl one⟩
  have r2 : readers.schedule.Tr mid (.effect 2 (.load 2 0 [0])) finished :=
    ⟨_, _, ⟨Issue.read 2 (.inr rfl) zero, fun _ ne => Function.update_of_ne ne ..⟩,
      .load 1 ⟨readAcc, 0, ()⟩ rfl zero⟩
  exact ⟨_, .stepL writeTick (.stepL r1 (.stepL r2 .refl)), rfl⟩

private theorem ra_write :
    Step (initial zeroMem) (.store 0 0 [1]) (store (initial zeroMem) 0 0 [1] 1) :=
  .store _ _ _ _ _ (by decide) rfl (fun _ _ => Nat.zero_lt_one)

theorem new_then_old_allowed : Runs readers start finished zeroMem newThenOld
    (writeMem zeroMem 0 [1]) := by
  let w := store (initial zeroMem) 0 0 [1] 1
  let r := load w 1 0 [1] (fun _ => 1)
  have first : Step w (.load 1 0 [1]) r := by
    refine .load _ _ _ _ _ rfl ?_
    intro x hx
    have : x = 0 := by simp [InSpan] at hx; omega
    subst x
    exact ⟨le_rfl, le_rfl⟩
  have second : Step r (.load 2 0 [0]) (load r 2 0 [0] (fun _ => 0)) := by
    refine .load _ _ _ _ _ rfl ?_
    intro x hx
    have : x = 0 := by simp [InSpan] at hx; omega
    subst x
    exact ⟨le_rfl, Nat.zero_le _⟩
  exact (runs_iff ..).mpr ⟨control, _, .cons ra_write (.cons first (.cons second (.nil _))),
    (store_latest ra_write (fun _ _ => le_rfl)).1⟩

private def pending : XState Nat := enqueue (xembed zeroMem) 0 0 [1]
private def committed : XState Nat := xembed (writeMem zeroMem 0 [1])

private theorem no_flush {m : Mem} {v : XState Nat} (h : XFlushes (xembed m) v) :
    v = xembed m := by
  cases h.cases_head with
  | inl eq => exact eq.symm
  | inr ex =>
    obtain ⟨_, step, _⟩ := ex
    cases step with
    | head _ _ _ _ oldest => cases oldest

private theorem one_flush {v : XState Nat} (h : XFlushes pending v) :
    v = pending ∨ v = committed := by
  rcases h.cases_head with eq | ⟨_, step, tail⟩
  · exact .inl eq.symm
  · cases step with
    | head t a bs rest oldest =>
      have ht : t = 0 := by
        by_contra ne
        simp [pending, enqueue, xembed, ne] at oldest
      subst t
      simp [pending, enqueue, xembed] at oldest
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := oldest
      have empty : Function.update pending.buffer 0 [] = fun _ => [] := by
        simp [pending, enqueue, xembed]
      rw [empty] at tail
      exact .inr (no_flush tail)

theorem new_then_old_forbidden (v : XState Nat) :
    ¬ Visible.Runs (readers.run Control.tso XFlush) (start, xembed zeroMem)
      newThenOld (finished, v) := by
  intro h
  obtain ⟨_, run⟩ := (Visible.tso_execution_iff _ _ _ _ _ _ (.inr (fun _ => rfl))).mp h
  cases run with
  | cons w tail =>
    obtain ⟨x, _, pre, instr, post⟩ := w
    have eq := no_flush pre
    subst x
    cases instr
    cases tail with
    | cons r tail =>
      obtain ⟨y, _, pre, instr, after⟩ := r
      rcases one_flush (post.trans pre) with eq | eq
      · subst y
        cases instr with
        | load _ _ _ data => cases data
      · subst y
        cases instr
        cases tail with
        | cons r _ =>
          obtain ⟨z, _, pre, instr, _⟩ := r
          have eq := no_flush (after.trans pre)
          subst z
          cases instr with
          | load _ _ _ data => cases data

theorem undrained_counterexample :
    (∃ v, Visible.Runs (readers.run Control.tso XFlush) (start, xembed zeroMem)
      [.store 0 0 [1]] (written, v) ∧ v.memory = zeroMem) ∧
    ¬ Runs readers start written zeroMem [.store 0 0 [1]] zeroMem := by
  constructor
  · refine ⟨pending, (Visible.tso_iff ..).mpr ⟨⟨_, .stepL writeTick .refl, rfl⟩, pending,
      .cons ⟨_, _, .refl, .store .., .refl⟩ (.nil _), .refl⟩, rfl⟩
  · intro h
    obtain ⟨_, s, run, eq⟩ := (runs_iff ..).mp h
    cases run with
    | cons st tail =>
      cases tail
      have written := (store_latest st (fun _ _ => le_rfl)).1
      have wrong := congrFun (written.symm.trans eq) 0
      cases wrong

end Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus.Proofs
