module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Stock.Defs
import Silmaril.Wasm.Execution.ForthEngine.Source.Thms
import Silmaril.Wasm.Execution.ForthEngine.Machine.Thms

/-! # Comparing resident instructions with signed Forth primitives -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source.Stock.Proofs

open Silmaril.Calculi.Forth.Concrete (Prim)
open Silmaril.Calculi.Forth.Variants

variable {b : Bounds} {env : Machine.Env} {p : Prim} {xs ys : List Cell} {t : Machine.State}

private theorem div_eq (y x : Cell) (zs : List Cell) :
    calculate .div 0 (y :: x :: zs) =
      if overflows .div (y :: x :: zs) then .error .divOverflow
      else (Signed.apply .div (y :: x :: zs)).mapError status := by
  have zero : y.toInt = 0 ↔ y = 0 := BitVec.toInt_inj (x := y) (y := 0)
  have quot : x.sdiv y = BitVec.ofInt 32 (x.toInt.tdiv y.toInt) :=
    BitVec.toInt_inj.mp (by rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt])
  by_cases hy : y = 0
  · subst y
    simp [calculate, ordinary?, overflows, Machine.quotient, Signed.apply]
    rfl
  · simp only [calculate, ordinary?, overflows, Machine.quotient, Signed.apply,
      Bool.and_eq_true, beq_iff_eq, zero, hy, ↓reduceIte, quot]
    split <;> rfl

theorem calculate_eq (p : Prim) (xs : List Cell) :
    calculate (stock p).op (stock p).imm xs =
      if overflows p xs then .error .divOverflow else (Signed.apply p xs).mapError status := by
  cases p
  case div =>
    rcases xs with _ | ⟨y, _ | ⟨x, zs⟩⟩
    · rfl
    · rfl
    · exact div_eq y x zs
  case stack op => cases op <;> rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
  all_goals rcases xs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

theorem dataStep_eq (b : Bounds) (env : Machine.Env) (p : Prim) (xs : List Cell) :
    dataStep b env (stock p) xs = result b env p xs := by
  unfold dataStep result
  rw [calculate_eq]
  split <;> rfl

theorem result_ok_iff :
    result b env p xs = .ok ys ↔
      overflows p xs = false ∧ Signed.apply p xs = .ok ys ∧
        (ys.length ≤ xs.length ∨ (ys.length ≤ b.data.toNat ∧ env.need ys.length = true)) := by
  unfold result
  split
  · simp_all
  cases ha : Signed.apply p xs with
  | error _ => simp_all [Except.mapError, bind, Except.bind]
  | ok zs =>
    simp only [Except.mapError, bind, Except.bind, checkGrowth]
    grind

theorem ne_builtin (p : Prim) : (stock p).op ≠ .builtin := by
  cases p
  case stack op => cases op <;> decide
  all_goals decide

theorem openStep_eq (h : t.fetch = some (stock p).pair) :
    Machine.openStep b env t = .done (applyResult t (result b env p t.data)) := by
  rw [Machine.openStep_fetch h, dispatch_data _ _ _ _ (ne_builtin p), dataStep_eq]

theorem step_eq (h : t.fetch = some (stock p).pair) :
    Machine.step b env t = applyResult t (result b env p t.data) := by
  rw [Machine.step, openStep_eq h]
  rfl

private theorem error_ne_ok {e : Status} (h : result b env p xs = .error e) : e ≠ .ok := by
  unfold result at h
  split at h
  · cases h; decide
  cases hs : Signed.apply p xs with
  | error err =>
    rw [hs] at h
    cases h
    cases err <;> decide
  | ok zs =>
    simp only [hs, Except.mapError, bind, Except.bind, checkGrowth] at h
    grind

theorem success_iff (h : t.fetch = some (stock p).pair) :
    Machine.step b env t = (t.next ys, .ok) ↔
      overflows p t.data = false ∧ Signed.apply p t.data = .ok ys ∧
        (ys.length ≤ t.data.length ∨ (ys.length ≤ b.data.toNat ∧ env.need ys.length = true)) := by
  rw [step_eq h, ← result_ok_iff]
  cases hr : result b env p t.data with
  | error e => simp [applyResult, error_ne_ok hr]
  | ok zs => simp [applyResult, Machine.State.next]

theorem fault_iff (h : t.fetch = some (stock p).pair) {e : Status} (he : e ≠ .ok) :
    (Machine.step b env t).2 = e ↔ result b env p t.data = .error e := by
  rw [step_eq h]
  cases result b env p t.data <;> simp [applyResult, Ne.symm he]

theorem fault (h : t.fetch = some (stock p).pair) (he : (Machine.step b env t).2 ≠ .ok) :
    (Machine.step b env t).1 = t := by
  rw [step_eq h, (fault_iff h he).mp rfl]
  rfl

theorem retry (h : t.fetch = some (stock p).pair) (he : (Machine.step b env t).2 ≠ .ok)
    {env' : Machine.Env} (ok : result b env' p xs = .ok ys) :
    Machine.step b env' { (Machine.step b env t).1 with data := xs } = (t.next ys, .ok) := by
  rw [fault h he, step_eq (t := { t with data := xs }) h, ok]
  rfl

theorem retry_allocation (h : t.fetch = some (stock p).pair)
    (he : (Machine.step b env t).2 = .allocation) :
    ∃ ys, Signed.apply p t.data = .ok ys ∧ t.data.length < ys.length ∧
      ys.length ≤ b.data.toNat ∧ env.need ys.length = false ∧
      ∀ env' : Machine.Env, env'.need ys.length = true →
        Machine.step b env' (Machine.step b env t).1 = (t.next ys, .ok) := by
  have hr := (fault_iff h (by decide : Status.allocation ≠ .ok)).mp he
  rw [fault h (by simp [he])]
  unfold result at hr
  split at hr
  · cases hr
  rename_i no
  cases hs : Signed.apply p t.data with
  | error err =>
    rw [hs] at hr
    cases err <;> cases hr
  | ok ys =>
    simp only [hs, Except.mapError, bind, Except.bind, checkGrowth] at hr
    have hg : t.data.length < ys.length ∧ ys.length ≤ b.data.toNat ∧
        env.need ys.length = false := by grind
    exact ⟨ys, rfl, hg.1, hg.2.1, hg.2.2, fun _ grant =>
      (success_iff h).mpr ⟨Bool.eq_false_iff.mpr no, hs, Or.inr ⟨hg.2.1, grant⟩⟩⟩

end Silmaril.Wasm.Execution.ForthEngine.Source.Stock.Proofs
