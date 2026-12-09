module

public import Silmaril.Logic.Milawa.Level4.IffLiteral.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional
import Silmaril.Proofs.Logic.Milawa.Level4.Theory

public section

namespace Silmaril.Milawa.Level4.IffLiteral.Proofs

open Formula (pequal por pnot)
open Level1 (Derives)
open ReplaceLiteral (literal)
open Level4.Proofs.Propositional
open Level4.Proofs.Theory

private theorem matchClaimEq {method : String} {claim : Formula} {shape : Shape} {a : Term}
    (ok : matchClaim method claim = some (shape, a)) :
    method = shape.method ∧ claim = shape.claim a := by
  unfold matchClaim at ok
  split at ok <;> cases ok <;> exact ⟨rfl, rfl⟩

theorem sourceOk_iff (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk method claim premises extrasNil = true ↔ SourceGuard method claim premises extrasNil := by
  constructor
  · intro ok
    obtain ⟨extra, step⟩ := Bool.and_eq_true_iff.mp ok
    clear ok
    split at step
    · rename_i shape a p row hit
      cases right : shape.rowRight row with
      | none => simp [right] at step
      | some b =>
        simp only [right, decide_eq_true_eq] at step
        have ⟨tag, result⟩ := matchClaimEq hit
        exact ⟨extra, shape, a, b, tag, result, step⟩
    · contradiction
  · rintro ⟨extra, shape, a, b, rfl, rfl, rfl⟩
    cases shape <;>
      simp [sourceOk, matchClaim, Shape.method, Shape.claim, Shape.premises,
        Shape.rowRight, iffRight, equivalent, iffTerm, literal, Object.nil, Object.truth, extra]

variable {ctx : Context}

private def side (p : Option Formula) (a : Formula) : Formula :=
  match p with
  | none => a
  | some p => por p a

private theorem sideWf {p : Option Formula} {a : Formula} (h : Derives ctx (side p a)) :
    a.wellFormed ctx.hasArity = true :=
  match p with
  | none => Level1.derives_wellFormed h
  | some _ => (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).2

private theorem lift (p : Option Formula) {a b : Formula}
    (h : Derives ctx (side p a)) (rule : Derives ctx b) : Derives ctx (side p b) :=
  match p with
  | none => rule
  | some _ => expand (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).1
      (Bool.and_eq_true_iff.mp (syntaxOk h)).1 rule

private theorem applyWith (p : Option Formula) {a b : Formula}
    (h : Derives ctx (side p a)) (rule : Derives ctx (side p (por (pnot a) b))) :
    Derives ctx (side p b) :=
  match p with
  | none => applyImplication h rule
  | some _ => applyDisjoined h rule

private theorem applyNegative (p : Option Formula) {a b : Formula}
    (h : Derives ctx (side p (pnot a))) (rule : Derives ctx (por a b)) :
    Derives ctx (side p b) :=
  match p with
  | none => contract (cut rule (commute (expand
      (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed rule)).2
      (Bool.and_eq_true_iff.mp (syntaxOk rule)).2 h)))
  | some _ => commute (cut rule (commute h))

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def qnil : Term := .quote .nil
private def qt : Term := .quote .truth

private theorem iffTermOk (facts : Wrapper.Facts ctx) {a b : Term}
    (wa : TermOk ctx a) (wb : TermOk ctx b) : TermOk ctx (iffTerm a b) := by
  simp [TermOk, iffTerm, Term.wellFormed, Arguments.wellFormed, Arguments.length,
    facts.iffArity, functionName, wa, wb]

private theorem iffParts {a b : Term} (wf : TermOk ctx (iffTerm a b)) : TermOk ctx a ∧ TermOk ctx b := by
  have args := (Bool.and_eq_true_iff.mp wf).2
  exact ⟨(Bool.and_eq_true_iff.mp args).1,
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp args).2).1⟩

private theorem fromLiteral (facts : Wrapper.Facts ctx) (p : Option Formula) {a : Term}
    (h : Derives ctx (side p (literal a))) : Derives ctx (side p (equivalent a qt)) := by
  have aw := (Bool.and_eq_true_iff.mp (sideWf h)).1
  let f := por (pequal x qnil) (equivalent x qt)
  have wf : f.wellFormed ctx.hasArity = true :=
    porOk rfl (pequalOk (iffTermOk facts (a := x) (b := qt) rfl rfl) rfl)
  have rule : Derives ctx (por (pequal a qnil) (equivalent a qt)) :=
    instantiate (theoremMember facts (f := f) (by decide) wf) [("X", a)]
      (by simp [substitutionOk, variableName, termSyntax aw])
      (porOk (pequalOk aw rfl) (pequalOk (iffTermOk facts aw (b := qt) rfl) rfl))
  exact applyNegative p h rule

private theorem transTruth (facts : Wrapper.Facts ctx) (p : Option Formula) {a b : Term}
    (h : Derives ctx (side p (equivalent a b))) (h' : Derives ctx (side p (equivalent b qt))) :
    Derives ctx (side p (equivalent a qt)) := by
  have ⟨wa, wb⟩ := iffParts (a := a) (b := b) (Bool.and_eq_true_iff.mp (sideWf h)).1
  let f := por (pnot (equivalent x y)) (por (pnot (equivalent y z)) (equivalent x z))
  have sourceWf : f.wellFormed ctx.hasArity = true :=
    porOk (pequalOk (iffTermOk facts (a := x) (b := y) rfl rfl) rfl)
      (porOk (pequalOk (iffTermOk facts (a := y) (b := z) rfl rfl) rfl)
        (pequalOk (iffTermOk facts (a := x) (b := z) rfl rfl) rfl))
  have rule : Derives ctx (por (pnot (equivalent a b))
      (por (pnot (equivalent b qt)) (equivalent a qt))) :=
    instantiate (theoremMember facts (f := f) (by decide) sourceWf)
      [("X", a), ("Y", b), ("Z", qt)] (by
        simp [substitutionOk, variableName, termSyntax wa, termSyntax wb, show qt.syntaxOk = true from rfl])
      (porOk (sideWf (a := equivalent a b) h) (porOk (sideWf (a := equivalent b qt) h')
        (pequalOk (iffTermOk facts wa (b := qt) rfl) rfl)))
  exact applyWith p h' (applyWith p h (lift p h rule))

private theorem toLiteral (facts : Wrapper.Facts ctx) (p : Option Formula) {a : Term}
    (h : Derives ctx (side p (equivalent a qt))) : Derives ctx (side p (literal a)) := by
  have wt := (Bool.and_eq_true_iff.mp (sideWf h)).1
  have wa := (iffParts (a := a) (b := qt) wt).1
  let f := por (pnot (pequal x qt)) (literal x)
  have rule : Derives ctx (por (pnot (equivalent a qt)) (literal (iffTerm a qt))) :=
    instantiate (theoremMember facts (f := f) (by decide) rfl) [("X", iffTerm a qt)]
      (by simp [substitutionOk, variableName, termSyntax wt])
      (porOk (sideWf (a := equivalent a qt) h) (pequalOk wt (b := qnil) rfl))
  let f' := por (literal x) (pequal (iffTerm x qt) qnil)
  have sourceWf : f'.wellFormed ctx.hasArity = true :=
    porOk rfl (pequalOk (iffTermOk facts (a := x) (b := qt) rfl rfl) rfl)
  have rule' : Derives ctx (por (literal a) (pequal (iffTerm a qt) qnil)) :=
    instantiate (theoremMember facts (f := f') (by decide) sourceWf) [("X", a)]
      (by simp [substitutionOk, variableName, termSyntax wa])
      (porOk (pequalOk wa (b := qnil) rfl) (pequalOk wt rfl))
  exact applyNegative p (applyWith p h (lift p h rule)) (commute rule')

private theorem substitute (facts : Wrapper.Facts ctx) (p : Option Formula) {a b : Term}
    (h : Derives ctx (side p (literal b))) (row : Derives ctx (side p (equivalent a b))) :
    Derives ctx (side p (literal a)) :=
  toLiteral facts p (transTruth facts p row (fromLiteral facts p h))

private theorem update {a b : Term} {p : Formula} (facts : Wrapper.Facts ctx)
    (h : Derives ctx (por p (literal b))) (row : Derives ctx (equivalent a b)) :
    Derives ctx (por (literal a) p) :=
  commute (substitute facts (some p) h (lift (some p) h row))

theorem derives {method : String} {claim : Formula} {premises : List Formula} {extrasNil : Bool}
    (facts : Wrapper.Facts ctx) (accepted : sourceOk method claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Derives ctx child) : Derives ctx claim := by
  obtain ⟨_, shape, a, b, _, rfl, rfl⟩ := (sourceOk_iff method claim premises extrasNil).mp accepted
  cases shape with
  | plain =>
    exact substitute facts none (children (literal b) (by simp [Shape.premises]))
      (children (equivalent a b) (by simp [Shape.premises]))
  | disjoined p =>
    exact substitute facts (some p) (children (por p (literal b)) (by simp [Shape.premises]))
      (children (por p (equivalent a b)) (by simp [Shape.premises]))
  | updateLast p =>
    exact update facts (children (por p (literal b)) (by simp [Shape.premises]))
      (children (equivalent a b) (by simp [Shape.premises]))
  | updateMiddle p q =>
    have h := children (por p (por (literal b) q)) (by simp [Shape.premises])
    have row := children (equivalent a b) (by simp [Shape.premises])
    exact assoc (disjoinedCommute (update facts (assoc (commute (assoc h))) row))

end Silmaril.Milawa.Level4.IffLiteral.Proofs
