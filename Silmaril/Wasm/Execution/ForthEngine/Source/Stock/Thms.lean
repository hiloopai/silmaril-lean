module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Stock.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Stock.Agreement

/-! # Atomic execution of signed Forth words at any resident position -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source.Stock

open Silmaril.Calculi.Forth.Concrete (Prim)
open Silmaril.Calculi.Forth.Variants

variable {b : Bounds} {env : Machine.Env} {p : Prim} {xs ys : List Cell} {t : Machine.State}

/-- Even a word that copies or drops a pair occupies one instruction. -/
theorem emit (p : Prim) (d : Directory) (i : Nat) :
    (ofConcrete p).width = 1 ∧ (ofConcrete p).emit d i = [(stock p).pair] := ⟨rfl, rfl⟩

/-- Applies to a live continuation, including one inside a loop or recursive call. -/
theorem fetch {r : Resident} {s : State} {k : Cont}
    (hr : Related r s t) (h : s.current = .act (stock p) k) : t.fetch = some (stock p).pair := by
  have pos := hr.current
  rw [h] at pos
  cases pos with | act hw _ => simpa only [Machine.State.fetch, hr.code] using hw

/-- Comparison before applying the engine's resource limits. -/
theorem calculate_eq (p : Prim) (xs : List Cell) :
    calculate (stock p).op (stock p).imm xs =
      if overflows p xs then .error .divOverflow else (Signed.apply p xs).mapError status :=
  Proofs.calculate_eq p xs

/-- The two semantics intentionally differ on this pair, for every untouched tail. -/
theorem div_overflow (xs : List Cell) :
    Signed.apply .div (-1 :: 0x80000000 :: xs) = .ok (0x80000000 :: xs) ∧
      result b env .div (-1 :: 0x80000000 :: xs) = .error .divOverflow := ⟨rfl, rfl⟩

theorem dataStep_eq (b : Bounds) (env : Machine.Env) (p : Prim) (xs : List Cell) :
    dataStep b env (stock p) xs = result b env p xs :=
  Proofs.dataStep_eq b env p xs

theorem ne_builtin (p : Prim) : (stock p).op ≠ .builtin :=
  Proofs.ne_builtin p

theorem source_step_eq (prog : Program) {s : State} {k : Cont} (h : s.current = .act (stock p) k) :
    step prog b env s = match result b env p s.data with
      | .ok ys => (⟨k, ys, s.saved⟩, .ok)
      | .error e => (s, e) := by
  simp only [step, openStep, h, Cont.view, ne_builtin, ↓reduceIte, dataStep_eq]
  cases result b env p s.data <;> rfl

theorem openStep_eq (h : t.fetch = some (stock p).pair) :
    Machine.openStep b env t = .done (applyResult t (result b env p t.data)) :=
  Proofs.openStep_eq h

/-- Signed Forth observes only a fault code. The engine also retains the
entire logical state at the faulting instruction. -/
theorem step_eq (h : t.fetch = some (stock p).pair) :
    Machine.step b env t = applyResult t (result b env p t.data) :=
  Proofs.step_eq h

/-- Growth needs a single grant for the final depth. Non-growing words
need no extra slot, even when the stack is at capacity. -/
theorem success_iff (h : t.fetch = some (stock p).pair) :
    Machine.step b env t = (t.next ys, .ok) ↔
      overflows p t.data = false ∧ Signed.apply p t.data = .ok ys ∧
        (ys.length ≤ t.data.length ∨ (ys.length ≤ b.data.toNat ∧ env.need ys.length = true)) :=
  Proofs.success_iff h

theorem fault_iff (h : t.fetch = some (stock p).pair) {e : Status} (he : e ≠ .ok) :
    (Machine.step b env t).2 = e ↔ result b env p t.data = .error e :=
  Proofs.fault_iff h he

theorem fault (h : t.fetch = some (stock p).pair) (he : (Machine.step b env t).2 ≠ .ok) :
    (Machine.step b env t).1 = t :=
  Proofs.fault h he

/-- Repair the input or change the allocation decision without re-entering
the program. Successful retry advances once and retains the return stack. -/
theorem retry (h : t.fetch = some (stock p).pair) (he : (Machine.step b env t).2 ≠ .ok)
    {env' : Machine.Env} (ok : result b env' p xs = .ok ys) :
    Machine.step b env' { (Machine.step b env t).1 with data := xs } = (t.next ys, .ok) :=
  Proofs.retry h he ok

/-- After allocation failure, a grant for the final depth alone suffices. -/
theorem retry_allocation (h : t.fetch = some (stock p).pair)
    (he : (Machine.step b env t).2 = .allocation) :
    ∃ ys, Signed.apply p t.data = .ok ys ∧ t.data.length < ys.length ∧
      ys.length ≤ b.data.toNat ∧ env.need ys.length = false ∧
      ∀ env' : Machine.Env, env'.need ys.length = true →
        Machine.step b env' (Machine.step b env t).1 = (t.next ys, .ok) :=
  Proofs.retry_allocation h he

end Silmaril.Wasm.Execution.ForthEngine.Source.Stock
