module

public import Silmaril.Calculi.SSABridge.Dataflow.Model

/-! # Evaluation in the separating model at the two native typing derivations -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Dataflow

open Isotope SSABridge.Dataflow Model

variable {P E : Type}

private def join (f : P) (p : Value P E × Value P E) : SetM (Value P E) :=
  pure (.node f p.1 p.2)

private theorem pair_join (f : P) (x y : SetM (Value P E)) :
    (Elgot.ParallelPairing.bindPair x y >>= join f) =
      (x >>= fun a => y >>= fun b => pure (.node f a b)) := by
  simp only [Elgot.ParallelPairing.bindPair, bind_assoc, pure_bind, join]

private theorem share_join (f : P) (x : SetM (Value P E)) :
    (x >>= fun a => Elgot.ParallelPairing.bindPair (pure a) (pure a) >>= join f) =
      (x >>= fun a => pure (.node f a a)) := by
  simp only [pair_join, pure_bind]

theorem iterRun_eq (a : Plan P E) : iterRun a = a.outcomes := by
  induction a with
  | input i => cases i <;> rfl
  | request e a ih => exact congrArg (fun s => s >>= answers e) ih
  | node f a b ia ib | fork f a b ia ib =>
    change (Elgot.ParallelPairing.bindPair (iterRun a) (iterRun b) >>= join f) = _
    rw [ia, ib, pair_join]
    rfl
  | share f a ia =>
    change (iterRun a >>= fun x => Elgot.ParallelPairing.bindPair (pure x) (pure x) >>= join f) = _
    rw [ia, share_join]
    rfl

theorem parRun_eq (a : Plan P E) : parRun a = a.outcomes := by
  induction a with
  | input i => cases i <;> rfl
  | request e a ih => exact congrArg (fun s => s >>= answers e) ih
  | node f a b ia ib =>
    change (Elgot.ParallelPairing.bindPair (parRun a) (parRun b) >>= join f) = _
    rw [ia, ib, pair_join]
    rfl
  | fork f a b ia ib =>
    change ((id <$> Elgot.ParallelPairing.bindPair (parRun a) (parRun b)) >>= join f) = _
    rw [id_map, ia, ib, pair_join]
    rfl
  | share f a ia =>
    change (parRun a >>= fun x => Elgot.ParallelPairing.bindPair (pure x) (pure x) >>= join f) = _
    rw [ia, share_join]
    rfl

variable {a b : Plan P E}

theorem iter_outcomes
    (h : LetIter.LocallyNameless.AbortEquiv false .nil β (toIter a.source) (toIter b.source) B) :
    a.outcomes = b.outcomes := by
  rw [← iterRun_eq, ← iterRun_eq]
  exact LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil (atom P E)
    (instructions P E) (respectsPure P E) h _ _ (inputs P E)

theorem par_outcomes (h : LetParIter.Equiv false .nil a.typing b.typing) :
    a.outcomes = b.outcomes := by
  rw [← parRun_eq, ← parRun_eq]
  let _ := types P E
  let _ := nativeInstructions P E
  exact LetParIter.sound (ε := Bool) Elgot.Nondet.parallelPairing h _ _

end Silmaril.Calculi.SSABridge.Proofs.Dataflow
