module

public import Silmaril.Machine.MemInterface.V2.Sail.Retirement.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Retirement.Adequacy
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Retirement.Effects

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Retirement.Proofs

open Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.Bir9 (Block Env Stmt runStmts)
open Silmaril.X86.Ext (leValue leBytes loadN storeN)
open V2.X86 V2.X86.Bridge

open MachineIR (State)
open Silmaril.X86 (fetchWindow)
open Process.Memory

private def pushCode := MachineIR.lookup pushTable

private def pushInst : MachineIR.Source := .int (.base (.base (.str9 (.ext9 (.ext8 (.base (.push .rax)))))))

private theorem push_valid : MachineIR.validate [0x50] (.bir pushBlock) := by decide +kernel

private theorem fetched : MachineIR.fetch pushState = .ok (pushInst, [0x50]) := by
  have mem0 : pushState.memory.fetchBytes 0 1 = some [0x50] := by
    have perm : pushState.memory.checkSpan .execute 0 1 := by decide +kernel
    rw [fetchBytes, readWith, ite_eq_left perm]
    simp [readBacking, pushState]
  have mem1 : pushState.memory.fetchBytes 1 1 = none := by
    have perm : pushState.memory.checkSpan .execute 1 1 = false := by decide +kernel
    simp [fetchBytes, readWith, perm]
  have win : fetchWindow pushState.memory 15 0 = [0x50] := by
    rw [fetchWindow, mem0]
    change 0x50 :: fetchWindow pushState.memory 14 1 = _
    rw [fetchWindow, mem1]
  have dec : MachineIR.decode [0x50] = some (pushInst, 1) := by decide +kernel
  have exactDec : MachineIR.decodeExact [0x50] = some pushInst := by decide +kernel
  have pc : pushState.cpu.core.rip.toNat = 0 := rfl
  simp only [MachineIR.fetch, Silmaril.X86.maxInstrLength, pc, win, dec, mem0, exactDec, List.length_singleton, and_self, ↓reduceIte]

private theorem push_enter : admitted pushCode pushState pushBlock :=
  ⟨⟨[0x50], .bir pushBlock⟩, pushInst, rfl, fetched, push_valid, rfl⟩

theorem push_example (b : RaceLadder.Model) :
    ∃ t, MachineIR.checkedStep (MachineIR.lookup pushTable) pushState = .ok (.ok t) ∧
      RaceLadder.Runs b (program (MachineIR.lookup pushTable)) (.boundary 1 pushState)
        (.boundary 0 t) (heap pushState.memory) [.store () 16 pushed] (heap t.memory) ∧
      t.cpu.core.read .rsp = 16 ∧ heap t.memory 16 = some 7 := by
  let m := { pushState.memory with bytes := install pushState.memory.bytes 16 pushed }
  have write : pushState.memory.writeBytes 16 pushed = some m := by
    have perm : pushState.memory.checkSpan .write 16 pushed.length := by decide +kernel
    rw [writeBytes, ite_eq_left perm]
  let v := { entry pushState with mem := m }
  let t := retire pushState pushBlock v
  let e : XEvent Unit := .store () 16 pushed
  have eff : Effect (entry pushState) (.push (.sub (.reg .rsp) (.imm 8)) (.reg .rax)) e v :=
    .push write
  have node : Issue (.inside 0 pushState pushBlock pushBlock.stmts (entry pushState)) e
      (.inside 0 pushState pushBlock [] v) := .data eff
  obtain ⟨cmd, r, obs⟩ := offers eff
  have sc : RaceLadder.Runs .sc (program pushCode) (.boundary 1 pushState) (.boundary 0 t)
      (heap pushState.memory) [e] (heap t.memory) := by
    apply (Visible.sc_iff ..).mpr
    refine ⟨⟨[.silent (), .effect () e, .silent ()], ?_, rfl⟩, ?_⟩
    · exact .stepL (Private.enter push_enter)
        (.stepL ⟨cmd, r, ⟨e, obs, node⟩, obs⟩ (.stepL Private.leave .refl))
    · change Execution SCStep _ _ (heap m)
      rw [write_heap write]; exact .cons (.store _ _ _ _) (.nil _)
  have ok := (lift (p := .writesOnly) (RaceLadder.base_to_checked sc)).1
  refine ⟨t, ?_, RaceLadder.sc_to_base sc, ?_, ?_⟩
  · cases h : MachineIR.checkedStep pushCode pushState <;> simp [MachineIR.run, h] at ok
    rename_i r
    cases r <;> simp_all [pushCode]
  · unfold t v m; decide +kernel
  · exact writeBytes_get write 0 (by decide)

end Silmaril.Machine.MemInterface.V2.Sail.Retirement.Proofs
