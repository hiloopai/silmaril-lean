module

public import Silmaril.Calculi.Forth.Defs
import Silmaril.Proofs.Calculi.Forth.Evaluation

/-! # Adequacy of finite Forth execution -/

public section

namespace Silmaril.Calculi.Forth

variable {A N P : Type} {M : Machine A N P} {c : State A N P} {r t : Outcome A}

theorem run_sound {n : Nat} (h : M.run n c = some r) : Eval M c r :=
  Proofs.sound h

theorem run_stable {n m : Nat} (h : M.run n c = some r) (hle : n ≤ m) :
    M.run m c = some r :=
  Proofs.stable h hle

theorem eval_iff_run : Eval M c r ↔ ∃ n, M.run n c = some r :=
  ⟨Proofs.complete, fun ⟨_, h⟩ => run_sound h⟩

/-- All sufficiently large budgets agree, including on a terminal language fault. -/
theorem Eval.eventually (h : Eval M c r) : ∃ n, ∀ m ≥ n, M.run m c = some r := by
  obtain ⟨n, hn⟩ := eval_iff_run.mp h
  exact ⟨n, fun _ hm => run_stable hn hm⟩

theorem Eval.deterministic (h : Eval M c r) (g : Eval M c t) : r = t :=
  Proofs.deterministic h g

/-- Adding definitions without changing any bound address preserves every
successful run, even if it uses recursive calls. Lookup failures may change. -/
theorem run_extends {d : Dictionary A N P} (h : ∀ n b, M.dict n = some b → d n = some b)
    {k : Nat} {s : List A} (hr : M.run k c = some (.ok s)) :
    { M with dict := d }.run k c = some (.ok s) :=
  Proofs.runExtends h hr

/-- Stack operations commute with *every* cell mapping, including on short stacks. -/
theorem StackOp.apply_map {A B : Type} (a : A → B) (op : StackOp) (s : List A) :
    op.apply (s.map a) = (op.apply s).map (List.map a) :=
  Proofs.stackMap a op s

end Silmaril.Calculi.Forth
