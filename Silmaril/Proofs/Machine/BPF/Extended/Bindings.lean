module

public import Silmaril.Machine.BPF.Extended.Defs
import Silmaril.Machine.BPF.ISA.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.Extended
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Extended
open ISA ISA.Extended
variable {H K H' K' σ : Type} {cfg : Config} {p : Program H K}

theorem fetch_map (h : H → H') (k : K → K') (pc : Int) :
    fetch (p.map (Insn.map h k)) pc = (fetch p pc).map (Insn.map h k) := by
  induction p generalizing pc with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, fetch, Insn.slots_map]
    split
    · rfl
    · split
      · rfl
      · apply ih

theorem step_map (h : H → H') (k : K → K') (choose : Oracle H' K' σ) (s : State σ) :
    step cfg (p.map (Insn.map h k)) choose s =
      step cfg p (fun req => choose (req.map h k)) s := by
  simp only [step, dispatch, fetch_map]
  cases fetch p s.pc with
  | none => rfl
  | some i => cases i <;> rfl

theorem Step_map (h : H → H') (k : K → K') (env : Environment H' K' σ)
    (s : State σ) (r : StepResult σ) :
    Step cfg (p.map (Insn.map h k)) env s r ↔ Step cfg p (env.pull h k) s r := by
  simp only [Step, dispatch, fetch_map]
  cases fetch p s.pc with
  | none => rfl
  | some i => cases i <;> rfl

theorem run_map (h : H → H') (k : K → K') (d : Driver H' K' σ) (n : Nat) (s : State σ) :
    run cfg (p.map (Insn.map h k)) d n s = run cfg p (d.pull h k) n s := by
  induction n generalizing d s with
  | zero => rfl
  | succ n ih =>
    rw [run, run, step_map]
    change (match step cfg p (d.pull h k 0) s with
      | .stop why t => RunResult.stop why t
      | .next t => run cfg (p.map (Insn.map h k)) d.tail n t) = _
    cases step cfg p (d.pull h k 0) s with
    | stop => rfl
    | next t => exact ih d.tail t

theorem Run_map (h : H → H') (k : K → K') (env : Environment H' K' σ)
    (n : Nat) (s : State σ) (r : RunResult σ) :
    Run cfg (p.map (Insn.map h k)) env n s r ↔ Run cfg p (env.pull h k) n s r := by
  constructor
  · intro path
    induction path with
    | exhausted => exact .exhausted _
    | stop edge => exact .stop ((Step_map h k env _ _).mp edge)
    | next edge _ ih => exact .next ((Step_map h k env _ _).mp edge) ih
  · intro path
    induction path with
    | exhausted => exact .exhausted _
    | stop edge => exact .stop ((Step_map h k env _ _).mpr edge)
    | next edge _ ih => exact .next ((Step_map h k env _ _).mpr edge) ih

end Silmaril.Proofs.Machine.BPF.Extended
