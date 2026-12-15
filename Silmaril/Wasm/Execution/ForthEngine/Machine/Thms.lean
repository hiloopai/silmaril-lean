module

public import Silmaril.Wasm.Execution.ForthEngine.Machine.Spec
public import Silmaril.Wasm.Execution.ForthEngine.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Capacity

/-! # Behavioral and resource guarantees for the list machine -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine

variable {b : Bounds} {env : Env} {s : State} {imm : Cell} {op : Op}

theorem openStep_fetch (h : s.fetch = some (op.tag, imm)) :
    openStep b env s = dispatch b env s op imm := by
  simp only [openStep, h, Op.decode_tag]

theorem step_fetch (h : s.fetch = some (op.tag, imm)) :
    step b env s = exec b env s op imm := by
  simp only [step, openStep_fetch h, exec]

theorem preflight_ok {id : Cell} {r : Request} (h : preflight b env s id = .ok r) :
    r.id = id ∧ env.arity id = some (r.args.length, r.outputs) ∧
      r.args.reverse ++ r.rest = s.data ∧ r.rest.length + r.outputs ≤ b.data.toNat :=
  Proofs.preflightOk h

theorem openStep_valid (h : Fits b s) : (openStep b env s).Valid b s :=
  Proofs.validOpen h

theorem exec_safe (h : Fits b s) : Safe b s (exec b env s op imm) :=
  Proofs.finish h (Proofs.validDispatch h op imm)

theorem step_safe (h : Fits b s) : Safe b s (step b env s) :=
  Proofs.finish h (openStep_valid h)

theorem run_fits (h : Fits b s) (n : Nat) :
    Fits b (run b env n s).1 ∧ (run b env n s).1.code = s.code :=
  Proofs.runFits h n

theorem run_add (i j : Nat) (s : State) :
    run b env (i + j) s =
      if (run b env i s).2 = .ok then run b env j (run b env i s).1 else run b env i s :=
  Proofs.runAdd i j s

theorem pagesFor_le_iff (n pages : Nat) : pagesFor n ≤ pages ↔ n < pages * 4096 := by
  unfold pagesFor; omega

/-- The last zero-based slot of a nonempty allocation determines its page count. -/
theorem slot_fits (lane : Lane) (i : Cell) (pages : Nat) :
    (Loc.slot lane i).fits pages ↔ pagesFor (i.toNat + 1) ≤ pages := by
  rw [Loc.slot_fits_iff, pagesFor_le_iff]

theorem space_iff (pages : Nat) (grow : Nat → Bool) (n : Nat) :
    space pages grow n = true ↔ pagesFor n ≤ pages ∨
      (pages < pagesFor n ∧ pagesFor n ≤ 65536 ∧ grow (pagesFor n - pages) = true) := by
  unfold space; grind

/-- Failure preserves the logical VM. Pages and provider state may change. -/
theorem Transition.valid {W E : Type} {provider : Provider W E} {c d : Config W}
    {arity : W → Cell → Option (Nat × Nat)} {permit : Nat → Bool} {sig : Signal E}
    (hs : Transition b arity provider permit c d sig) (hb : b.valid) (h : c.Valid b) :
    d.Valid b ∧ c.pages ≤ d.pages ∧ d.state.code = c.state.code ∧
      (sig ≠ .status .ok → d.state = c.state) :=
  Proofs.handles hb h (openStep_valid h.1) hs

end Silmaril.Wasm.Execution.ForthEngine.Machine
