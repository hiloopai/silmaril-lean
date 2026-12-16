module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Model

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Proofs

open Silmaril.MLIR
open Traces (target treeObserves)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ R : Ctx} {k : Kind}

theorem run_quote (c : Block O Γ k) : run M (quote c) = eval M c := by
  induction c with
  | done _ => rfl
  | letOp op xs next ih => exact congrArg (call M op xs) ih
  | letIf t a b d ha hb hd =>
    change choose M t (run M (quote a)) (run M (quote b)) (run M (quote d)) = _
    rw [ha, hb, hd]; rfl
  | letWhile a t b d ha ht hb hd =>
    change loop M (run M (quote a)) (run M (quote t)) (run M (quote b)) (run M (quote d)) = _
    rw [ha, ht, hb, hd]; rfl

variable (c d : Block O Γ (.yield R))

theorem observe_eq (x : Arith.Env Γ) (s : M.State) :
    (observe c).denote (model M) (fun _ => (x, s)) =
      {o | treeObserves (target M (lower c) (input M x) s) o} := by
  change {o | treeObserves (chain M (run M (quote c) (x, s)) (publish M)) o} = _
  rw [run_quote, lower_tree]; rfl

theorem satisfaction :
    (equation c d).Holds (model M) ↔
      ∀ e s o, treeObserves (target M (lower c) e s) o ↔ treeObserves (target M (lower d) e s) o := by
  rw [(input_surjective M (I := Γ)).forall]
  change (∀ f : Fin 1 → Point M Γ, ∀ _ : Fin 1,
    (observe c).denote (model M) f = (observe d).denote (model M) f) ↔ _
  constructor
  · intro h x s
    have eq := h (fun _ => (x, s)) 0
    erw [observe_eq, observe_eq] at eq
    exact Set.ext_iff.mp eq
  · intro h f _
    have eq : f = fun _ => ((f 0).1, (f 0).2) := funext fun i => congrArg f (Subsingleton.elim i 0)
    rw [eq]
    erw [observe_eq, observe_eq]
    exact Set.ext (h _ _)

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Proofs
