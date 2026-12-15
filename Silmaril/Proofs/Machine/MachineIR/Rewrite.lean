module

public import Silmaril.Machine.MachineIR.Rewrite.Defs
import Silmaril.Machine.MachineIR.Thms
import Silmaril.X86.Bir9.Thms

public section
namespace Silmaril.Proofs.Machine.MachineIR.Rewrite
open Silmaril.Machine.MachineIR
open Silmaril.Machine.MachineIR.Rewrite
open Silmaril.X86.Bir9

theorem clear_den (env : Env) (e : E) : (clear e).den env = e.den env := by
  unfold clear
  split
  · split
    · rename_i he
      simp [E.den, Silmaril.X86.Ext.AluOp.resultN, he]
    · rfl
  · split
    · rename_i he
      simp [E.den, Silmaril.X86.Ext.AluOp.resultN, he]
    · rfl
  · rfl

private theorem lookup_clear (env : Env) (r : Silmaril.X86.Reg) (xs : List (Silmaril.X86.Reg × E)) :
    (lookupE r (xs.map fun (t, e) => (t, clear e))).den env = (lookupE r xs).den env := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨t, e⟩ := head
    by_cases h : r = t <;> simp [lookupE, h, ih, clear_den]

private theorem state_clear (env : Env) (b : Block) : (clearRegs b).state env = b.state env := by
  have regs : (fun r => ((clearRegs b).reg r).den env) = fun r => (b.reg r).den env := by
    funext r
    rw [block_reg, block_reg]
    exact lookup_clear env r b.regs
  simp only [Block.state, regs]
  rfl

private theorem run_clear (b : Block) (s : XState) (m : Silmaril.Process.Memory) :
    (clearRegs b).run s m = b.run s m := by
  simp only [Block.run, show (clearRegs b).stmts = b.stmts from rfl]
  split <;> simp only [state_clear]

theorem normalize_eval (op : Op) (s : State) : (normalize op).eval s = op.eval s := by
  cases op with
  | bir b => simp only [normalize, Op.eval, run_clear, Block.simp_run]
  | prim i n => rfl

theorem check_sound {a b : Op} (h : check a b = true) : b.eval = a.eval := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  funext s
  rw [← normalize_eval b, ← h.2, normalize_eval]

theorem propose_sound {candidates : Op → Option Op} {op : Op} {f : State → Result}
    (h : propose candidates op = some f) : f = op.eval := by
  simp [propose, Option.bind_eq_some_iff] at h
  obtain ⟨b, _, hc, rfl⟩ := h
  exact check_sound hc

theorem select_sound (backends : List Backend)
    (sound : ∀ backend ∈ backends, ∀ op f, backend op = some f → f = op.eval) :
    select backends = Op.eval := by
  funext op
  induction backends with
  | nil => rfl
  | cons head rest ih =>
    rw [select]
    cases h : head op with
    | some f => exact sound head (by simp) op f h
    | none => exact ih fun g hg => sound g (List.mem_cons_of_mem _ hg)

end Silmaril.Proofs.Machine.MachineIR.Rewrite
