module

public import Silmaril.Process.LPS.Machines.MaurerPGA.Example
public import Silmaril.Process.LPS.RunHelpers
import Silmaril.Proofs.Process.LPS.Machines.MaurerPGA.Relocation

public section

namespace Silmaril.Proofs.Process.LPS.Machines.MaurerPGA.Example

open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines.MaurerPGA
open Silmaril.Process.LPS.Machines.MaurerPGA.Example
open Silmaril.Semantics
open Silmaril.Elgot.ITree (vis)

-- The normal syscall table is used, including the regular short-write rule.
private theorem write_dispatch (i : SyscallInput) (h : i.sysno = 64) (m : Model)
    (o : Outcome SyscallEffect) :
    dispatch specTable i m o ↔ writeSpec (fd32 (i.arg 0)) (i.arg 1) (i.arg 2) i m o := by
  have lookup : lookupArm specTable i.sysno.toNat =
      some (arm 64 "write" (fun i => writeSpec (fd32 (i.arg 0)) (i.arg 1) (i.arg 2))) := by
    rw [h]
    rfl
  simp only [dispatch, lookup, arm]

private theorem exit_dispatch (i : SyscallInput) (h : i.sysno = 94) (m : Model)
    (o : Outcome SyscallEffect) :
    dispatch specTable i m o ↔ exitSpec (i.arg 0) i m o := by
  have lookup : lookupArm specTable i.sysno.toNat =
      some (arm 94 "exit_group" (fun i => exitSpec (i.arg 0))) := by
    rw [h]
    rfl
  simp only [dispatch, lookup, arm]

private def writeEffect (buf : Word) : SyscallEffect := (mkEffect 1 [] []).withCopyins [(buf, 1)]

private theorem write_spec (i : SyscallInput) (buf : Word) (m : Model)
    (channel : fdLookup m.fds 1#64 = some (.channel 1#64)) (loaded : i.mem buf = some 65)
    (o : Outcome SyscallEffect) :
    writeSpec 1 buf 1 i m o ↔ o = .ok (writeEffect buf) m [.writeEv 1 65] := by
  have source : writeSource i.mem buf 1#64 = [65] := by
    change (match i.mem buf with | none => [] | some b => [b]) = _
    rw [loaded]
  have range : modeledRwRangeWith accessOkb buf 1#64 = true := rfl
  have selected (ds : List Byte) :
      (1 ≤ ds.length ∧ (ds.length : Int) ≤ rwCountClamp 1#64 ∧ ds = [65#8].take ds.length) ↔
        ds = [65#8] := by
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      change (ds.length : Int) ≤ 1 at h₂
      have length : ds.length = 1 := by omega
      simpa only [length, List.take_succ_cons, List.take_zero] using h₃
    · rintro rfl
      decide
  cases o <;>
    simp [writeSpec, writeSpecWith, Bind.bind, Sys.bind, Sys.input, Sys.getModel,
      channel, wIs0, range, source, selected, Sys.choose, Sys.emit, recordCopyins,
      retOnly, Sys.pure, writeEffect, lenWord]; tauto

private theorem exit_spec (i : SyscallInput) (m : Model) (o : Outcome SyscallEffect) :
    exitSpec 0 i m o ↔ o = .ok (mkEffect 0 [] []) (m.withHalted 0) [] := by
  cases o <;> simp [exitSpec, Bind.bind, Sys.bind, Sys.modify, retOnly, Sys.pure, and_assoc, and_left_comm, and_comm]

private noncomputable abbrev DemoIsa := maurerPgaIsa code
private abbrev DemoConfig := Config DemoIsa
private abbrev DemoStep := SStep (isa := DemoIsa) [] (dispatch specTable) noFilter
private abbrev DemoExec := Omni.Exec (isa := DemoIsa) [] (dispatch specTable) noFilter

private noncomputable def filled (p : Placement) : State :=
  ⟨p, ⟨fun _ => 0, Function.update (fun _ => some 0) buffer (some 65)⟩,
    cursorEquiv (PGA.extractAt code 1), none⟩

private noncomputable def pend (s : State) (t : Trap) (pc : Nat) : State :=
  { s with pending := some ⟨t, fun _ => cursorEquiv (PGA.extractAt code pc)⟩ }

set_option maxRecDepth 2048 in
private theorem fill_step (p : Placement) (m : Model) :
    DemoIsa.step [] (initial p m).ms = .ok ⟨filled p, [(p.address buffer, 1)]⟩ := by
  change projectStep p (logicalStep _ (cursorEquiv (PGA.extractAt code 0)) none) = _
  rw [PGA.extract_basic code 0 (.local (.store ⟨.buffer, .imm 0⟩ (.imm 65))) rfl,
    logicalStep_vis]
  rfl

private theorem trap_step (s : State) (t : Trap) (pc : Nat)
    (cursor : s.cursor = cursorEquiv (PGA.extractAt code pc))
    (pending : s.pending = none) (inst : code.at pc = .basic (.trap t)) :
    DemoIsa.step [] s = .ok ⟨pend s t (pc + 1), []⟩ := by
  change projectStep s.placement (logicalStep s.logical s.cursor s.pending) = _
  have vis_eq := PGA.extract_basic code pc (.trap t) inst
  rw [pending, cursor, vis_eq, logicalStep_vis]
  cases s with
  | mk placement logical cur pending' =>
    change cur = _ at cursor
    subst cur
    rw [vis_eq]
    rfl

private theorem instr_only {s s' : State} {m : Model} {acc : List (Word × Nat)}
    (running : m.halted = none) (lazy : m.vmLazy = [])
    (pending : DemoIsa.svcPending s = none) (step : DemoIsa.step [] s = .ok ⟨s', acc⟩)
    {Q : Omni.Post DemoIsa} (next : DemoExec ⟨s', m⟩ Q) :
    DemoExec ⟨s, m⟩ Q := by
  have account := Progress.accountStep_of_noLazy (isa := DemoIsa) s s' m acc lazy step
  apply Omni.exec_step_only (.instr running pending account)
  · intro evs st h
    cases h <;> simp_all
    cases account
    rfl
  · exact next

private theorem write_input (p : Placement) (m : Model) (o : Outcome SyscallEffect)
    (channel : fdLookup m.fds 1#64 = some (.channel 1#64)) :
    dispatch specTable (sysInput DemoIsa [] (pend (filled p) write 2) 64) m o ↔
      o = .ok (writeEffect (p.address buffer)) m [.writeEv 1 65] := by
  let i := sysInput DemoIsa [] (pend (filled p) write 2) 64
  change dispatch specTable i m o ↔ _
  rw [write_dispatch i rfl]
  have args : fd32 (i.arg 0) = 1 ∧ i.arg 1 = p.address buffer ∧ i.arg 2 = 1 :=
    ⟨rfl, rfl, rfl⟩
  rw [args.1, args.2.1, args.2.2]
  apply write_spec i _ m channel
  change readByte (pend (filled p) write 2) (p.address buffer) = _
  refine (read_address (pend (filled p) write 2) buffer).trans ?_
  change Function.update (fun _ : Addr => some (0 : Byte)) buffer (some 65) buffer = some 65
  exact Function.update_self ..

private noncomputable def afterWrite (p : Placement) : State :=
  advancePastSvc (applyEffect (pend (filled p) write 2) (writeEffect (p.address buffer)))

private theorem write_next (p : Placement) (m : Model) (running : m.halted = none)
    (lazy : m.vmLazy = []) (channel : fdLookup m.fds 1#64 = some (.channel 1#64))
    {Q : Omni.Post DemoIsa}
    (next : DemoExec ⟨afterWrite p, m⟩ (fun tr o => Q (.writeEv 1 65 :: tr) o)) :
    DemoExec ⟨pend (filled p) write 2, m⟩ Q := by
  let s := pend (filled p) write 2
  let eff := writeEffect (p.address buffer)
  have syscall (o : Outcome SyscallEffect) :
      dispatch specTable (sysInput DemoIsa [] s 64) m o ↔ o = .ok eff m [.writeEv 1 65] :=
    write_input p m o channel
  have pending : DemoIsa.svcPending s = some 64 := rfl
  have materialized := Progress.materializeModelAccesses_noLazy m (syscallEffectAccesses eff) lazy
  have h : DemoStep ⟨s, m⟩ [.writeEv 1 65] (.next ⟨afterWrite p, m⟩) :=
    .syscall running pending ((syscall _).mpr rfl) (by simp [noFilter]) running materialized
  apply Omni.exec_step_only h
  · intro evs st step
    cases step <;> simp_all [Model.killedBy, Model.halted]
    rfl
  · exact next

private theorem exit_input (s : State) (m : Model) (pc : Nat) (o : Outcome SyscallEffect) :
    dispatch specTable (sysInput DemoIsa [] (pend s exit pc) 94) m o ↔
      o = .ok (mkEffect 0 [] []) (m.withHalted 0) [] := by
  let i := sysInput DemoIsa [] (pend s exit pc) 94
  change dispatch specTable i m o ↔ _
  rw [exit_dispatch i rfl]
  exact exit_spec i m o

private theorem exit_next (s : State) (m : Model) (pc : Nat) (running : m.halted = none)
    {Q : Omni.Post DemoIsa}
    (post : Q [.exitEv 0 m.fs] (.halt ⟨pend s exit pc, m.withHalted 0⟩)) :
    DemoExec ⟨pend s exit pc, m⟩ Q := by
  let c := pend s exit pc
  have syscall (o : Outcome SyscallEffect) :
      dispatch specTable (sysInput DemoIsa [] c 94) m o ↔
        o = .ok (mkEffect 0 [] []) (m.withHalted 0) [] :=
    exit_input s m pc o
  have pending : DemoIsa.svcPending c = some 94 := rfl
  have h : DemoStep ⟨c, m⟩ [.exitEv 0 m.fs] (.next ⟨c, m.withHalted 0⟩) :=
    .exit running pending ((syscall _).mpr rfl) rfl rfl
  apply Omni.exec_step_only h
  · intro evs st step
    cases step <;> simp_all [Model.halted, Model.withHalted, Model.killedBy, Model.fs]
  · exact .halt (by simp [Model.halted, Model.withHalted]) post

theorem exact_run (p : Placement) (m : Model) (running : m.halted = none)
    (lazy : m.vmLazy = []) (channel : fdLookup m.fds 1#64 = some (.channel 1#64)) :
    Omni.Exec [] (dispatch specTable) noFilter (initial p m)
      (fun tr o => tr = trace m ∧ ¬ Omni.IsError o) := by
  apply instr_only running lazy rfl (fill_step p m)
  apply instr_only running lazy rfl (trap_step (filled p) write 1 rfl rfl rfl)
  apply write_next p m running lazy channel
  apply instr_only running lazy rfl (trap_step (afterWrite p) exit 2 rfl rfl rfl)
  apply exit_next (afterWrite p) m 3 running
  exact ⟨rfl, id⟩

end Silmaril.Proofs.Process.LPS.Machines.MaurerPGA.Example
