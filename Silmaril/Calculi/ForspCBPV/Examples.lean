module

public import Silmaril.Calculi.ForspCBPV.Programs
public import Silmaril.Calculi.ForspCBPV.Thms
meta import Silmaril.Calculi.ForspCBPV.Programs
meta import Silmaril.Calculi.ForspCBPV.Reference
import Silmaril.Proofs.Calculi.ForspCBPV.Programs

/-! Infinite executions, recursive arithmetic and concrete machine checks. -/

public section
namespace Silmaril.Calculi.ForspCBPV.Examples

theorem loop_diverges (δ : Ops Int64) : Diverges δ .nil loop :=
  Proofs.loop_diverges δ

theorem loop_forever (fuel : Nat) : ∃ c, run fuel (compile loop) = .more c :=
  run_diverges (compile_diverges (M := reference) (loop_diverges _) [] {}) fuel

theorem ignoreOmega_cbn : CBN.Eval .nil ignoreOmega (.lit 7) :=
  .app .lam .lit

theorem ignoreOmega_cbv : CBV.Diverges .nil ignoreOmega :=
  Proofs.ignoreOmega_cbv

theorem ignoreOmega_cbn_returns : Returns reference (CBN.compile ignoreOmega) [] {} (.data 7) :=
  compile_literal (M := reference) (CBN.translate_sound ignoreOmega_cbn) [] {}

theorem ignoreOmega_cbv_forever (fuel : Nat) : ∃ c, run fuel (CBV.compile ignoreOmega) = .more c :=
  run_diverges (CBV.compile_diverges (M := reference) ignoreOmega_cbv [] {}) fuel

theorem capture_eval (δ : Ops Int64) : Eval δ .nil capture (.ret (.lit 12)) :=
  .bind (.ret rfl) (.bind (.ret rfl) (.bind (.ret rfl) (.force rfl (.ret rfl))))

theorem falling_eval (count : Nat) (start : Int64) :
    Eval arithmetic .nil (fallingProgram count start) (.ret (.lit (falling count start))) :=
  Proofs.falling_eval count start

/-- The same recursive functional works for every count and starting word. -/
theorem falling_returns (count : Nat) (start : Int64) :
    Returns reference (compile (fallingProgram count start)) [] {} (.data (falling count start)) :=
  compile_literal (M := reference) (falling_eval count start) [] {}

theorem factorial_returns (n : Nat) :
    Returns reference (compile (factorial n)) [] {} (.data (falling n (Int64.ofNat n))) :=
  falling_returns n (Int64.ofNat n)

/-- Observe only successful computations with exactly one numeric result. -/
@[expose] def number? (r : Forsp.ListResult String Int64 Forsp.Reference.Prim Forsp.Reference.World) :
    Option Int64 :=
  match r with
  | .done ⟨_, [.data d], _⟩ => some d
  | _ => none

#guard number? (run 500 (CBV.compile (church true))) == some 1
#guard number? (run 500 (CBV.compile (church false))) == some 2
#guard number? (run 500 (CBN.compile (church true))) == some 1
#guard number? (run 500 (CBN.compile (church false))) == some 2
#guard number? (run 50 (CBN.compile ignoreOmega)) == some 7
#guard number? (run 100 (compile capture)) == some 12
#guard number? (run 200 (compile (factorial 0))) == some 1
#guard number? (run 1500 (compile (factorial 5))) == some 120
#guard number? (run 500 (compile (fallingProgram 2 9))) == some 72
#guard number? (Forsp.Reference.run 1500 (compile (factorial 5))) == some 120

end Silmaril.Calculi.ForspCBPV.Examples
