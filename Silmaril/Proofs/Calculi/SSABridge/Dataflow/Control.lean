module

public import Silmaril.Calculi.SSABridge.Dataflow.Programs
public import Silmaril.Proofs.Calculi.SSABridge.Dataflow.Evaluation
public import Silmaril.Proofs.Calculi.SSABridge.Dataflow.Normalization
public import Silmaril.Proofs.Calculi.SSABridge.Dataflow.Separation

/-! # Two interpretations recover every arm of a case or loop -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Dataflow

open SSABridge.Dataflow Isotope Model

variable {P E : Type} {Δ : SSA.Ctx (sig P E)}

theorem outcomes_normal (a : Plan P E) : a.outcomes = a.normal.outcomes :=
  iter_outcomes (toIter_eqv (source_normal a))

theorem normal_of_outcomes {a b : Plan P E} (h : a.outcomes = b.outcomes) : a.normal = b.normal :=
  reduced_injective (reduced_normal a) (reduced_normal b)
    ((outcomes_normal a).symm.trans (h.trans (outcomes_normal b)))

private def tag (right : Bool) : Value P E ⊕ Value P E :=
  if right then .inr (.input false) else .inl (.input false)

private def select (right : Bool) (k : Value P E ⊕ Value P E → SetM (Value P E)) :=
  (pure (Value.input (P := P) (E := E) true) >>= fun _ => pure (tag right)) >>= k

private theorem select_eq (right : Bool) (k : Value P E ⊕ Value P E → SetM (Value P E)) :
    select right k = k (tag right) := by simp only [select, pure_bind]

private def once (f : Value P E → SetM (Value P E)) :=
  (pure PUnit.unit >>= fun _ => pure (.input true)) >>=
    Elgot.iter (fun a => (f a >>= fun x => pure (.inl x)) >>= pure)

private theorem once_eq (f : Value P E → SetM (Value P E)) :
    once f = f (.input true) := by
  unfold once
  rw [pure_bind, pure_bind, Elgot.LawfulElgotMonad.fixpoint]
  simp only [bind_pure, bind_assoc, pure_bind, Sum.elim_inl]

variable (right : Bool)

private def iterEval (x : Program P E Δ)
    (ρ : Semantics.BoundEnv (Ty.denote (atom P E)) (context Δ)) : SetM (Value P E) :=
  (derivation x.source).denote (Ty.denote (atom P E)) (instructions P E right) (fun x => x.elim) ρ

private def parEval (x : Program P E Δ)
    (ρ : letI := types P E; LetIter.ProofRelevant.Semantics.BoundDen (context Δ)) : SetM (Value P E) :=
  letI := types P E
  letI := nativeInstructions P E right
  LetParIter.denote (ε := Bool) Elgot.Nondet.parallelPairing x.typing PUnit.unit ρ

private def single (x : Value P E) : Semantics.BoundEnv (Ty.denote (atom P E)) (.snoc .nil B) :=
  Fin.cases x (fun i => i.elim0)

variable (l r : Plan P E)

private theorem iter_branch :
    iterEval right (.branch l r) (single (.input true)) =
      if right then r.outcomes else l.outcomes := by
  change select (P := P) (E := E) right _ = _
  refine (select_eq right _).trans ?_
  cases right
  · exact iterRun_eq false l
  · exact iterRun_eq true r

private theorem iter_loop :
    iterEval right (.loop l r) (fun i => i.elim0) =
      if right then r.outcomes else l.outcomes := by
  change once (fun x => iterEval right (.branch l r) (single x)) = _
  rw [once_eq, iter_branch]

private theorem par_branch :
    parEval right (.branch l r) (PUnit.unit, .input true) =
      if right then r.outcomes else l.outcomes := by
  change select (P := P) (E := E) right _ = _
  refine (select_eq right _).trans ?_
  cases right
  · exact parRun_eq false l
  · exact parRun_eq true r

private theorem par_loop :
    parEval right (.loop l r) PUnit.unit = if right then r.outcomes else l.outcomes := by
  change once (fun x => parEval right (.branch l r) (PUnit.unit, x)) = _
  rw [once_eq, par_branch]


variable {x y : Program P E Δ}

private theorem iterEval_eq
    (h : LetIter.LocallyNameless.AbortEquiv false .nil (context Δ) (toIter x.source) (toIter y.source) B)
    (ρ : Semantics.BoundEnv (Ty.denote (atom P E)) (context Δ)) :
    iterEval right x ρ = iterEval right y ρ :=
  LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil (atom P E) (instructions P E right)
    (respectsPure P E right) h _ _ ρ

private theorem parEval_eq (h : LetParIter.Equiv false .nil x.typing y.typing)
    (ρ : letI := types P E; LetIter.ProofRelevant.Semantics.BoundDen (context Δ)) :
    parEval right x ρ = parEval right y ρ := by
  let _ := types P E
  let _ := nativeInstructions P E right
  exact LetParIter.sound (ε := Bool) Elgot.Nondet.parallelPairing h _ ρ

theorem normal_of_iter
    (h : LetIter.LocallyNameless.AbortEquiv false .nil (context Δ) (toIter x.source) (toIter y.source) B) :
    x.normal = y.normal := by
  cases x <;> cases y
  case expr.expr => exact congrArg Program.expr (normal_of_outcomes (iter_outcomes h))
  case branch.branch =>
    have hl := iterEval_eq false h (single (.input true))
    have hr := iterEval_eq true h (single (.input true))
    rw [iter_branch, iter_branch] at hl hr
    exact congrArg₂ Program.branch (normal_of_outcomes hl) (normal_of_outcomes hr)
  case loop.loop =>
    have hl := iterEval_eq false h (fun i => i.elim0)
    have hr := iterEval_eq true h (fun i => i.elim0)
    rw [iter_loop, iter_loop] at hl hr
    exact congrArg₂ Program.loop (normal_of_outcomes hl) (normal_of_outcomes hr)

theorem normal_of_par
    (h : LetParIter.Equiv false .nil x.typing y.typing) :
    x.normal = y.normal := by
  cases x <;> cases y
  case expr.expr => exact congrArg Program.expr (normal_of_outcomes (par_outcomes h))
  case branch.branch =>
    have hl := parEval_eq false h (PUnit.unit, .input true)
    have hr := parEval_eq true h (PUnit.unit, .input true)
    rw [par_branch, par_branch] at hl hr
    exact congrArg₂ Program.branch (normal_of_outcomes hl) (normal_of_outcomes hr)
  case loop.loop =>
    have hl := parEval_eq false h PUnit.unit
    have hr := parEval_eq true h PUnit.unit
    rw [par_loop, par_loop] at hl hr
    exact congrArg₂ Program.loop (normal_of_outcomes hl) (normal_of_outcomes hr)

end Silmaril.Calculi.SSABridge.Proofs.Dataflow
