module

public import Silmaril.Machine.ArchFragment.X86.X87State.Pure.Defs
public import Silmaril.Machine.ArchFragment.X86.X87State.Thms
public import Silmaril.Machine.ArchFragment.X86.Fchs.Extended80.Thms
import Silmaril.Proofs.Machine.ArchFragment.X86.X87State.Pure.Execution

/-! # Commuting local execution with retirement and fetched FCHS -/

public section

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.X86.Features (MState Extension FeatureSet)
open Silmaril.X86.Features.Fpu

variable (cpu : Silmaril.X86.Features.State) (len : Nat) (mem : Silmaril.Process.Memory)

/-- Source exceptions, full-stack handling, delivery and hold agree with the extension. -/
theorem push_eq (v : BitVec 80) (e : Exc) (d : Bool) :
    commit cpu len mem (pushLocal cpu.x87 v e d) = pushValue cpu len mem v e d :=
  Proofs.Machine.ArchFragment.X86.X87State.push_eq cpu len mem v e d

theorem fchs_eq (s : State) : PureOp.fchs.eval s = signChange (rebuild s) :=
  Proofs.Machine.ArchFragment.X86.X87State.fchs_eq s

/-- All decoded outcomes, for arbitrary register images, masks, ES and precision controls. -/
theorem pure_exec (i : PureOp) :
    commit cpu len mem (i.eval (project cpu.x87)) = exec i.instr len cpu mem :=
  Proofs.Machine.ArchFragment.X86.X87State.pure_exec cpu len mem i

/-- The typed result at the CPU's RIP, including the complete retired state. -/
theorem fetched_fchs {F : FeatureSet} {exts : List Extension} {exit : Silmaril.X86.Word} {m : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : ext ∈ exts)
    (hf : m.memory.fetchBytes m.state.core.rip.toNat 2 = some [0xD9, 0xE0])
    (hx : F.has .x87 = true) (hp : (project m.state.x87).pending = false)
    (hn : (project m.state.x87).empty 0 = false) :
    ∃ t, PureOp.fchs.eval (project m.state.x87) = .ok t ∧
      Silmaril.X86.Features.step F exts exit m = .retired ⟨(install m.state t).advance 2, m.memory⟩ ∧
      let a := (project m.state.x87).st 0
      t.st 0 = { a with signExp := a.signExp ^^^ 0x8000 } ∧
        (t.st 0).classify = a.classify ∧ (t.st 0).datum = a.datum.neg := by
  obtain ⟨y, hr, hy, hv⟩ := X86.Fchs.step_extended80 (exit := exit) hd he hf hx hp hn
  exact ⟨project y, by simp [fchs_eq, signChange, hy], by simpa [install] using hr, hv⟩

end Silmaril.Machine.ArchFragment.X87State
