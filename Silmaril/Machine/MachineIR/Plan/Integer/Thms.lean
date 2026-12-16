module

public import Silmaril.Machine.MachineIR.Plan.Integer.Defs
public import Silmaril.Machine.MachineIR.Rewrite.Thms
import Silmaril.Proofs.Machine.MachineIR.Plan.Integer.Composition
import Silmaril.Proofs.Machine.MachineIR.Plan.Integer.Sound

/-! Integer plans preserve the complete result of sequential MachineIR execution. -/

public section
namespace Silmaril.Machine.MachineIR.Plan.Integer
open MachineIR (State Result Source Op)
open Silmaril.Process (Memory)

/-- The continuation runs with the previous plan's output memory, only on success. -/
theorem Effect.run_bind (p : Effect) (g : Summary) (m : Memory) :
    (p.bind g).run m = (p.run m).bind fun (c, t) => (g c).run t :=
  Proofs.Machine.MachineIR.Plan.Integer.run_bind p g m

theorem Summary.eval_seq (f g : Summary) (s : State) :
    (f.seq g).eval s = (f.eval s).bind g.eval :=
  Proofs.Machine.MachineIR.Plan.Integer.eval_seq f g s

theorem Summary.frame {p : Summary} {s t : State} (h : p.eval s = .ok t) :
    t.cpu.xmm = s.cpu.xmm ∧ t.cpu.mxcsr = s.cpu.mxcsr :=
  Proofs.Machine.MachineIR.Plan.Integer.frame h

/-- Exact rewrite, including errors, with no precondition on the machine state. -/
theorem summarize_sound {op : Op} {p : Summary} (h : summarize op = some p) (s : State) :
    op.eval s = p.eval s :=
  Proofs.Machine.MachineIR.Plan.Integer.summarize_sound h s

theorem source_eq {i : Source} {n : Nat} {p : Summary}
    (h : summarize (MachineIR.lower i n) = some p) (s : State) :
    i.exec n s = p.eval s := by
  rw [← MachineIR.lower_sound, summarize_sound h]

/-- Return the plan together with its kernel-checked rewrite. Rejection is distinct
from a runtime fault and does not produce a certificate. -/
@[expose] def certify (op : Op) : Option {p : Summary // op.eval = p.eval} :=
  match h : summarize op with
  | none => none
  | some p => some ⟨p, funext (summarize_sound h)⟩

/-- This composes operation evaluations. Control flow and fetch require a checked table. -/
theorem eval_pair {a b : Op} {f g : Summary} (ha : summarize a = some f)
    (hb : summarize b = some g) (s : State) :
    (a.eval s).bind b.eval = (f.seq g).eval s := by
  rw [Summary.eval_seq, summarize_sound ha, funext (summarize_sound hb)]

theorem backend_sound {op : Op} {f : State → Result} (h : backend op = some f) :
    f = op.eval := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (funext (summarize_sound hp)).symm

/-- Including this backend in a list of justified replacements leaves
every fetch refusal, stop and retirement unchanged. -/
theorem step_eq (tail : List MachineIR.Rewrite.Backend)
    (sound : ∀ b ∈ tail, ∀ op f, b op = some f → f = op.eval) (table : MachineIR.Table) :
    MachineIR.Rewrite.step (backend :: tail) table = MachineIR.checkedStep (MachineIR.lookup table) := by
  apply MachineIR.Rewrite.step_eq
  simp only [List.forall_mem_cons]
  exact ⟨fun _ _ h => backend_sound h, sound⟩

/-- Replace residual integer effects in the executable interpretation of
the bounded typed program. Missing and changed code still cause refusal. -/
theorem program_iff (table : MachineIR.Table) (k : Nat)
    (env : Silmaril.Isotope.LambdaSSA.Semantics.Env MachineIR.SSA.Datum) (s : State)
    (h : env 0 = .atom (.state s)) (v : Silmaril.Isotope.Value MachineIR.SSA.Datum) :
    Silmaril.Isotope.LambdaSSA.Semantics.Tm.Eval MachineIR.SSA.instr env
      (MachineIR.SSA.program table k) () v () ↔
    v = MachineIR.SSA.result (MachineIR.run (MachineIR.Rewrite.step [backend] table) k s) := by
  rw [step_eq [] (by simp)]
  exact MachineIR.SSA.program_iff _ _ _ _ h _

/-- The input check is computational and never compares Lean functions. -/
theorem covered_sound {bs : List X86.Byte} (h : covered bs = true) :
    ∃ op : Op, ∃ p : Summary,
      MachineIR.validate bs op = true ∧ summarize op = some p ∧ op.eval = p.eval := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨op, hc, hs⟩ := Option.bind_eq_some_iff.mp hp
  exact ⟨op, p, decide_eq_true hc, hs, funext (summarize_sound hs)⟩

theorem stackOr_valid : MachineIR.validate stackOr.bytes stackOr.op = true := by decide +kernel

theorem stackOr_summary : summarize stackOr.op = some stackPlan :=
  Proofs.Machine.MachineIR.Plan.Integer.stackOr_summary

theorem stackOr_eval (s : State) : stackOr.op.eval s = stackPlan.eval s :=
  summarize_sound stackOr_summary s

/-- Zero count succeeds even with unmapped source and destination. -/
theorem rep_zero {i : X86.Str9D.Str} (n : Nat) (s : State)
    (rep : i.rep = true) (zero : s.cpu.core.read .rcx = 0) :
    ((string i).withLength n).eval s =
      .ok { s with cpu := { s.cpu with core := { s.cpu.core with
                                       rip := s.cpu.core.rip + BitVec.ofNat 64 n } } } := by
  simp only [Summary.eval, Builder.withLength, string, rep, zero, and_self, ↓reduceIte]
  rfl

/-- A successful nonempty step retires exactly one element. -/
theorem rep_progress {i : X86.Str9D.Str} {n : Nat} {s t : State}
    (rep : i.rep = true) (nz : s.cpu.core.read .rcx ≠ 0)
    (h : ((string i).withLength n).eval s = .ok t) :
    t.cpu.core.read .rcx = s.cpu.core.read .rcx - 1 ∧
    t.cpu.core.rip = (if s.cpu.core.read .rcx - 1 = 0 then
      s.cpu.core.rip + BitVec.ofNat 64 n else s.cpu.core.rip) ∧
    Memory.WritesOnly s.memory t.memory (s.cpu.core.read .rdi).toNat i.width :=
  Proofs.Machine.MachineIR.Plan.Integer.rep_progress rep nz h

end Silmaril.Machine.MachineIR.Plan.Integer
