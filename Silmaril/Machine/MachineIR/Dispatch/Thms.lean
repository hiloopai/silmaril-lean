module

public import Silmaril.Machine.MachineIR.Dispatch.Defs
public import Silmaril.Machine.MachineIR.Rewrite.Thms
public import Silmaril.Machine.MachineIR.External.Thms
import Silmaril.Proofs.Machine.MachineIR.Dispatch

/-! Exact preservation of individual summaries, validated steps, finite
runs, lexical SSA observations and interleaved completed imports. -/

public section
namespace Silmaril.Machine.MachineIR.Dispatch

theorem summarize_sound {op : Op} {p : Summary} (h : summarize op = some p) :
    p.eval = op.eval := Proofs.Machine.MachineIR.Dispatch.summarize_sound h

theorem fromBytes_sound {bs : List X86.Byte} {p : Summary} (h : fromBytes bs = some p) :
    ∃ i, decodeExact bs = some i ∧ (∀ s, p.eval s = i.exec bs.length s) ∧
      ∀ b, p = .bir b → Scope.block b = true :=
  Proofs.Machine.MachineIR.Dispatch.fromBytes_sound h

/-- Strict symbolic translation with a kernel proof for all machine states. -/
@[expose] def certify (bs : List X86.Byte) : Option {p : Summary //
    ∃ i, decodeExact bs = some i ∧ (∀ s, p.eval s = i.exec bs.length s) ∧
      ∀ b, p = .bir b → Scope.block b = true} :=
  match h : fromBytes bs with
  | none => none
  | some p => some ⟨p, fromBytes_sound h⟩

theorem backend_sound (op : Op) (f : State → Result) (h : backend op = some f) :
    f = op.eval := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  exact summarize_sound hp

theorem step_eq (t : Table) : step t = checkedStep (lookup t) :=
  Rewrite.step_eq [backend] (by simpa using backend_sound) t

theorem run_sound (t : Table) (k : Nat) (s : State) {out : Result}
    (h : run (step t) k s = .ok out) : run sourceStep k s = .ok out := by
  rw [step_eq] at h
  exact MachineIR.run_sound _ _ _ h

theorem run_legacy (table : Table) (valid : legacyTable table = true)
    (k : Nat) {s t : State} (hr : run (step table) k s = .ok (.ok t)) :
    Execution.run X86.Str9FsXN.step k s.legacy = some t.legacy ∧ t.cpu.mxcsr = s.cpu.mxcsr := by
  rw [step_eq] at hr
  exact MachineIR.run_legacy table valid k hr

open Silmaril.Isotope.LambdaSSA in
theorem program_iff (t : Table) (k : Nat) (env : Semantics.Env SSA.Datum) (s : State)
    (h : env 0 = .atom (.state s)) (v : Silmaril.Isotope.Value SSA.Datum) :
    Semantics.Tm.Eval SSA.instr env (SSA.program t k) () v () ↔
      v = SSA.result (run (step t) k s) := by
  rw [step_eq]
  exact SSA.program_iff t k env s h v

open External in
theorem segments_sound {table : Table} {resolve : X86.Word → Option Symbol}
    {hidden : State → Nat → Prop} {handle : Option X86.Word}
    {w v : World} {a b : State} {tr : List (Symbol × Nat × Event)}
    (h : Segments (step table) resolve hidden handle w a tr v b) :
    Segments sourceStep resolve hidden handle w a tr v b := by
  rw [step_eq] at h
  exact External.segments_sound h

end Silmaril.Machine.MachineIR.Dispatch
