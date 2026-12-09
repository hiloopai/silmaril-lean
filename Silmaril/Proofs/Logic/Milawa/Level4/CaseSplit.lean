module

public import Silmaril.Logic.Milawa.Level4.CaseSplit.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.CaseSplit.Proofs

open Formula (por pnot)
open Level1 (Derives)
open Silmaril.Milawa.Level4.Proofs.Propositional

theorem sourceOk_iff (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk method claim premises extrasNil = true ↔ SourceGuard method claim premises extrasNil := by
  constructor
  · intro accepted
    obtain ⟨extras, ok⟩ := Bool.and_eq_true_iff.mp accepted
    clear accepted
    refine ⟨extras, ?_⟩
    by_cases tag : method = plainName
    · subst method
      simp only [beq_self_eq_true, ↓reduceIte] at ok
      split at ok
      next a x y z =>
        exact ⟨x, a, y, z, .inl ⟨rfl, rfl, of_decide_eq_true ok⟩⟩
      next => contradiction
    · by_cases tag' : method = disjoinedName
      · subst method
        have tagFalse : (disjoinedName == plainName) = false := by decide
        simp only [tagFalse, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at ok
        split at ok
        next p a x y z =>
          exact ⟨x, a, y, z, .inr ⟨p, rfl, rfl, of_decide_eq_true ok⟩⟩
        next => contradiction
      · simp [beq_iff_eq, tag, tag'] at ok
  · intro ⟨extras, x, a, y, z, matchGuard⟩
    rcases matchGuard with ⟨rfl, rfl, rfl⟩ | ⟨p, rfl, rfl, rfl⟩
    · simp [sourceOk, extras, result]
    · simp [sourceOk, extras, result, disjoinedName, plainName]

variable {ctx : Context}

private def instanceFormula (x a y z : Term) : Formula :=
  por (pnot (thenCase x a y)) (por (pnot (elseCase x a z)) (result x a y z))

private theorem caseInstance {x a y z : Term}
    (ob : Obligations ctx)
    (thenWf : (thenCase x a y).wellFormed ctx.hasArity = true)
    (elseWf : (elseCase x a z).wellFormed ctx.hasArity = true)
    (thenSyn : (thenCase x a y).syntaxOk = true) (elseSyn : (elseCase x a z).syntaxOk = true) :
    Derives ctx (instanceFormula x a y z) := by
  have isIf := ob.1
  have member := ob.2
  have theoremSyntax : casesTheorem.syntaxOk = true := by decide
  have theoremWf : casesTheorem.wellFormed ctx.hasArity = true := by
    simp [casesTheorem, thenCase, elseCase, result, Formula.wellFormed, Term.wellFormed,
      Arguments.wellFormed, Arguments.length, functionName, variableName, isIf]
  have thm : Derives ctx casesTheorem :=
    .step (method := .theorem) (premises := []) (extras := .none)
      (by simp [Level1.step, theoremSyntax, theoremWf, member]) (by simp)
  have aw : a.wellFormed ctx.hasArity (fun _ => true) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp thenWf).2).1
  have xw : x.wellFormed ctx.hasArity (fun _ => true) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp thenWf).1).1
  have yw : y.wellFormed ctx.hasArity (fun _ => true) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp thenWf).2).2
  have zw : z.wellFormed ctx.hasArity (fun _ => true) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp elseWf).2).2
  have asyn : a.syntaxOk = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp thenSyn).2).1
  have xs : x.syntaxOk = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp thenSyn).1).1
  have ys : y.syntaxOk = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp thenSyn).2).2
  have zs : z.syntaxOk = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp elseSyn).2).2
  refine .step (method := .instantiation) (premises := [casesTheorem])
    (extras := .substitution [("X", x), ("A", a), ("Y", y), ("Z", z)]) ?_ ?_
  · have eq : casesTheorem.substitute [("X", x), ("A", a), ("Y", y), ("Z", z)] =
        instanceFormula x a y z := rfl
    have syn : (result x a y z).syntaxOk = true := by
      simpa [result, Formula.syntaxOk, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed,
        functionName, Term.syntaxOk] using And.intro asyn (And.intro xs (And.intro ys zs))
    have wf : (result x a y z).wellFormed ctx.hasArity = true := by
      simp [result, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed, Arguments.length,
        functionName, isIf, aw, xw, yw, zw]
    have instanceSyntax : (instanceFormula x a y z).syntaxOk = true := by
      change ((thenCase x a y).syntaxOk && ((elseCase x a z).syntaxOk &&
        (result x a y z).syntaxOk)) = true
      simp [thenSyn, elseSyn, syn]
    have instanceWf : (instanceFormula x a y z).wellFormed ctx.hasArity = true := by
      simp [instanceFormula, Formula.wellFormed, thenWf, elseWf, wf]
    simp [Level1.step, instanceSyntax, instanceWf, eq, substitutionOk, variableName,
      asyn, xs, ys, zs]
  · intro g mem
    exact (List.mem_singleton.mp mem).symm ▸ thm

theorem derives {method : String} {claim : Formula} {premises : List Formula} {extrasNil : Bool}
    (obligations : Obligations ctx) (localOk : sourceOk method claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Derives ctx child) :
    Derives ctx claim := by
  obtain ⟨_, x, a, y, z, guard⟩ := (sourceOk_iff method claim premises extrasNil).mp localOk
  rcases guard with ⟨_, rfl, rfl⟩ | ⟨p, _, rfl, rfl⟩
  · have ht := children (thenCase x a y) (by simp)
    have he := children (elseCase x a z) (by simp)
    have instanceProof := caseInstance obligations (Level1.derives_wellFormed ht)
      (Level1.derives_wellFormed he) (syntaxOk ht) (syntaxOk he)
    exact applyImplication he (applyImplication ht instanceProof)
  · have ht := children (por p (thenCase x a y)) (by simp)
    have he := children (por p (elseCase x a z)) (by simp)
    have ⟨pw, tw⟩ := Bool.and_eq_true_iff.mp (Level1.derives_wellFormed ht)
    have ew := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed he)).2
    have ⟨ps, ts⟩ := Bool.and_eq_true_iff.mp (syntaxOk ht)
    have es := (Bool.and_eq_true_iff.mp (syntaxOk he)).2
    exact applyDisjoined he (applyDisjoined ht (expand pw ps (caseInstance obligations tw ew ts es)))

end Silmaril.Milawa.Level4.CaseSplit.Proofs
