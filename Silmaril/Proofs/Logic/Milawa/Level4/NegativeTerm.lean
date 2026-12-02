module

public import Silmaril.Logic.Milawa.Level4.NegativeTerm.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional
import Silmaril.Proofs.Logic.Milawa.Level4.Theory

public section

namespace Silmaril.Milawa.Level4.NegativeTerm.Proofs

open Formula (pequal pnot por)
open Level1 (Derives)
open AuxSplit (notTerm)
open Level4.Proofs.Propositional
open Level4.Proofs.Theory

variable {ctx : Context}

private def qnil : Term := .quote .nil
private def qt : Term := .quote .truth
private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"

private def ifNeg (a : Term) : Term := .call "IF" (.cons a (.cons qnil (.cons qt .nil)))

private def binary (name : String) (a b : Term) : Term := .call name (.cons a (.cons b .nil))

private theorem notOk (facts : Wrapper.Facts ctx) {t : Term} (wf : TermOk ctx t) :
    TermOk ctx (notTerm t) := by
  simp [TermOk, notTerm, Term.wellFormed, Arguments.wellFormed, Arguments.length,
    functionName, facts.notArity, wf]

private theorem reflexivity (facts : Wrapper.Facts ctx) {t : Term} (wf : TermOk ctx t) :
    Derives ctx (pequal t t) :=
  instantiate (axiomMember facts (f := pequal x x) (by decide) rfl) [("X", t)]
    (by simp [substitutionOk, variableName, termSyntax wf]) (pequalOk wf wf)

private theorem symmetry (facts : Wrapper.Facts ctx) {a b : Term}
    (h : Derives ctx (pequal a b)) : Derives ctx (pequal b a) := by
  have ⟨wa, wb⟩ := Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)
  let f := por (pnot (pequal x y)) (pequal y x)
  have rule : Derives ctx (por (pnot (pequal a b)) (pequal b a)) :=
    instantiate (theoremMember facts (f := f) (by decide) rfl) [("X", a), ("Y", b)]
      (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb])
      (porOk (pequalOk wa wb) (pequalOk wb wa))
  exact applyImplication h rule

private theorem transitivity (facts : Wrapper.Facts ctx) {a b c : Term}
    (h : Derives ctx (pequal a b)) (h' : Derives ctx (pequal b c)) : Derives ctx (pequal a c) := by
  have ⟨wa, wb⟩ := Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)
  have wc := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h')).2
  let f := por (pnot (pequal x y)) (por (pnot (pequal y z)) (pequal x z))
  have rule : Derives ctx (por (pnot (pequal a b)) (por (pnot (pequal b c)) (pequal a c))) :=
    instantiate (theoremMember facts (f := f) (by decide) rfl) [("X", a), ("Y", b), ("Z", c)]
      (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb, termSyntax wc])
      (porOk (pequalOk wa wb) (porOk (pequalOk wb wc) (pequalOk wa wc)))
  exact applyImplication h' (applyImplication h rule)

private theorem notCongruence (facts : Wrapper.Facts ctx) {a b : Term}
    (h : Derives ctx (pequal a b)) : Derives ctx (pequal (notTerm a) (notTerm b)) := by
  have ⟨wa, wb⟩ := Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)
  let f := por (pnot (pequal a b)) (pequal (notTerm a) (notTerm b))
  have wf : f.wellFormed ctx.hasArity = true :=
    porOk (pequalOk wa wb) (pequalOk (notOk facts wa) (notOk facts wb))
  have ok : Level1.functionalEqualityOk [] [] f = true := by
    simp [f, notTerm, Level1.functionalEqualityOk, Arguments.toList]
  have rule : Derives ctx f :=
    .step (method := .functionalEquality) (premises := []) (extras := .none)
      (by simp [Level1.step, ok, wf, formulaSyntax wf]) (by simp)
  exact applyImplication h rule

theorem negativeGuts_wellFormed {lhs a : Term} (found : negativeGuts lhs = some a)
    (wf : lhs.wellFormed ctx.hasArity (fun _ => true) = true) :
    a.wellFormed ctx.hasArity (fun _ => true) = true := by
  fun_cases negativeGuts lhs <;> simp only [negativeGuts] at found <;> cases found
  all_goals
    have args := (Bool.and_eq_true_iff.mp wf).2
    first
    | exact (Bool.and_eq_true_iff.mp args).1
    | exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp args).2).1

private theorem useTemplate (facts : Wrapper.Facts ctx) {lhs a : Term}
    (wf : TermOk ctx lhs) (aw : TermOk ctx a) (f : Formula) (mem : f ∈ Wrapper.requiredTheorems)
    (sourceWf : f.wellFormed ctx.hasArity = true)
    (shape : f.substitute [("X", a)] = pequal lhs (notTerm a)) :
    Derives ctx (pequal lhs (notTerm a)) := by
  rw [← shape]
  exact instantiate (theoremMember facts mem sourceWf) [("X", a)]
    (by simp [substitutionOk, variableName, termSyntax aw])
    (shape ▸ pequalOk wf (notOk facts aw))

theorem standardize (facts : Wrapper.Facts ctx) {lhs a : Term}
    (found : negativeGuts lhs = some a) (wf : lhs.wellFormed ctx.hasArity (fun _ => true) = true) :
    Derives ctx (pequal lhs (notTerm a)) := by
  have aw := negativeGuts_wellFormed found wf
  fun_cases negativeGuts lhs <;> simp only [negativeGuts] at found
  · cases found
    exact reflexivity facts wf
  · cases found
    let f := pequal (notTerm x) (ifNeg x)
    have rule := axiomMember facts (f := f) (by decide) (by
      simp [f, x, notTerm, ifNeg, qnil, qt, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed,
        Arguments.length, facts.notArity, facts.ifArity, functionName, variableName])
    exact symmetry facts (instantiate rule [("X", a)]
      (by simp [substitutionOk, variableName, termSyntax aw]) (pequalOk (notOk facts aw) wf))
  · cases found
    apply useTemplate facts wf aw (pequal (binary "EQUAL" qnil x) (notTerm x)) (by decide) _ rfl
    simp [binary, qnil, x, notTerm, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed,
      Arguments.length, facts.notArity, facts.equalArity, functionName, variableName]
  · cases found
    apply useTemplate facts wf aw (pequal (binary "IFF" qnil x) (notTerm x)) (by decide) _ rfl
    simp [binary, qnil, x, notTerm, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed,
      Arguments.length, facts.notArity, facts.iffArity, functionName, variableName]
  · cases found
    apply useTemplate facts wf aw (pequal (binary "EQUAL" x qnil) (notTerm x)) (by decide) _ rfl
    simp [binary, qnil, x, notTerm, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed,
      Arguments.length, facts.notArity, facts.equalArity, functionName, variableName]
  · cases found
    apply useTemplate facts wf aw (pequal (binary "IFF" x qnil) (notTerm x)) (by decide) _ rfl
    simp [binary, qnil, x, notTerm, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed,
      Arguments.length, facts.notArity, facts.iffArity, functionName, variableName]
  · cases found

theorem standardizeDouble (facts : Wrapper.Facts ctx) {lhs inner a : Term}
    (outer : negativeGuts lhs = some inner) (nested : negativeGuts inner = some a)
    (wf : lhs.wellFormed ctx.hasArity (fun _ => true) = true) :
    Derives ctx (pequal lhs (notTerm (notTerm a))) :=
  transitivity facts (standardize facts outer wf)
    (notCongruence facts (standardize facts nested (negativeGuts_wellFormed outer wf)))

private theorem target_iff (method : String) (lhs rhs : Term) :
    target method lhs = some rhs ↔ Target method lhs rhs := by
  by_cases hs : method = "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR"
  · subst method
    simp [target, Target, eq_comm (a := rhs)]
  by_cases hd : method = "CLAUSE.STANDARDIZE-DOUBLE-NEGATIVE-TERM-BLDR"
  · subst method
    simp [target, Target, Option.bind_eq_some_iff, eq_comm (a := rhs)]
  have missing : target method lhs = none := by
    unfold target
    split <;> first | contradiction | rfl
  simp [missing, Target, hs, hd]

theorem sourceOk_iff (ctx : Context) (method : String) (claim : Formula)
    (premises : List Formula) (extrasNil : Bool) :
    sourceOk ctx method claim premises extrasNil = true ↔ SourceGuard ctx method claim premises extrasNil := by
  constructor
  · intro accepted
    obtain ⟨extra, matchOk⟩ := Bool.and_eq_true_iff.mp accepted
    clear accepted
    split at matchOk
    · rename_i lhs rhs
      obtain ⟨wf, matched⟩ := Bool.and_eq_true_iff.mp matchOk
      exact ⟨extra, rfl, lhs, rhs, rfl, wf, (target_iff method lhs rhs).mp (of_decide_eq_true matched)⟩
    · contradiction
  · rintro ⟨extra, rfl, lhs, rhs, rfl, wf, matched⟩
    simp [sourceOk, extra, wf, (target_iff method lhs rhs).mpr matched]

theorem derives {method : String} {claim : Formula} {premises : List Formula} {extrasNil : Bool}
    (facts : Wrapper.Facts ctx) (accepted : sourceOk ctx method claim premises extrasNil = true) :
    Derives ctx claim := by
  obtain ⟨_, _, lhs, rhs, rfl, wf, shape⟩ := (sourceOk_iff ctx method claim premises extrasNil).mp accepted
  rcases shape with ⟨_, a, found, rfl⟩ | ⟨_, inner, a, outer, nested, rfl⟩
  · exact standardize facts found wf
  · exact standardizeDouble facts outer nested wf

end Silmaril.Milawa.Level4.NegativeTerm.Proofs
