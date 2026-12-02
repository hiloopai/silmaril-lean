module

public import Silmaril.Logic.Milawa.Level4.CCStepLemmas.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.BuilderSupport
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.CCStepLemmas.Proofs

open Formula (pequal por pnot)
open Level1 (Derives)
open ReplaceLiteral (literal)
open Level4.Proofs.BuilderSupport
open Level4.Proofs.Propositional

private theorem matchClaimEq {method : String} {claim : Formula} {s : Shape} {a : Term}
    (h : matchClaim method claim = some (s, a)) : method = s.method ∧ claim = s.claim a := by
  unfold matchClaim at h
  split at h <;> cases h <;> exact ⟨rfl, rfl⟩

theorem sourceOk_iff (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk method claim premises extrasNil = true ↔ SourceGuard method claim premises extrasNil := by
  constructor
  · intro ok
    obtain ⟨extra, matched⟩ := Bool.and_eq_true_iff.mp ok
    clear ok
    split at matched
    · rename_i s a oldClause side lhs b hit
      have ⟨tag, result⟩ := matchClaimEq hit
      exact ⟨extra, s, a, b, tag, result, of_decide_eq_true matched⟩
    · contradiction
  · rintro ⟨extra, s, a, b, rfl, rfl, rfl⟩
    cases s <;>
      simp [sourceOk, matchClaim, Shape.method, Shape.claim, Shape.premises,
        equivalent, iffTerm, literal, Object.nil, Object.truth, extra]

variable {ctx : Context} {p : Formula}

local notation "x" => Term.var "X"
local notation "y" => Term.var "Y"
local notation "z" => Term.var "Z"
local notation "qnil" => Term.quote Object.nil
local notation "qt" => Term.quote Object.truth

private theorem addSide {f g : Formula} (h : Derives ctx (por p f)) (rule : Derives ctx g) :
    Derives ctx (por p g) :=
  expand (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).1
    (Bool.and_eq_true_iff.mp (syntaxOk h)).1 rule

private theorem rightWf {f : Formula} (h : Derives ctx (por p f)) : f.wellFormed ctx.hasArity = true :=
  (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).2

private theorem iffOk (facts : Wrapper.Facts ctx) {a b : Term}
    (wa : TermOk ctx a) (wb : TermOk ctx b) : TermOk ctx (iffTerm a b) :=
  binaryOk rfl facts.iffArity wa wb

private theorem iffParts {a b : Term} (wf : TermOk ctx (iffTerm a b)) : TermOk ctx a ∧ TermOk ctx b := by
  have args := (Bool.and_eq_true_iff.mp wf).2
  exact ⟨(Bool.and_eq_true_iff.mp args).1,
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp args).2).1⟩

private theorem fromLiteral (facts : Wrapper.Facts ctx) {a : Term}
    (h : Derives ctx (por p (literal a))) : Derives ctx (por p (equivalent a qt)) := by
  have wa := (Bool.and_eq_true_iff.mp (rightWf h)).1
  let f := por (pequal x qnil) (equivalent x qt)
  have wf : f.wellFormed ctx.hasArity = true := porOk rfl
    (pequalOk (iffOk facts (a := x) (b := qt) rfl rfl) rfl)
  have rule : Derives ctx (por (pequal a qnil) (equivalent a qt)) :=
    instantiate (theoremMember facts (f := f) (by decide) wf) [("X", a)]
      (by simp [substitutionOk, variableName, termSyntax wa])
      (porOk (pequalOk wa rfl) (pequalOk (iffOk facts wa (b := qt) rfl) rfl))
  exact commute (cut rule (commute h))

private theorem transTruth (facts : Wrapper.Facts ctx) {a b : Term}
    (h : Derives ctx (por p (equivalent a b))) (h' : Derives ctx (por p (equivalent b qt))) :
    Derives ctx (por p (equivalent a qt)) := by
  have ⟨wa, wb⟩ := iffParts (a := a) (b := b) (Bool.and_eq_true_iff.mp (rightWf h)).1
  let f := por (pnot (equivalent x y)) (por (pnot (equivalent y z)) (equivalent x z))
  have sourceWf : f.wellFormed ctx.hasArity = true :=
    porOk (pequalOk (iffOk facts (a := x) (b := y) rfl rfl) rfl)
      (porOk (pequalOk (iffOk facts (a := y) (b := z) rfl rfl) rfl)
        (pequalOk (iffOk facts (a := x) (b := z) rfl rfl) rfl))
  have rule : Derives ctx (por (pnot (equivalent a b))
      (por (pnot (equivalent b qt)) (equivalent a qt))) :=
    instantiate (theoremMember facts (f := f) (by decide) sourceWf)
      [("X", a), ("Y", b), ("Z", qt)]
      (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb,
        show (qt).syntaxOk = true from rfl])
      (porOk (rightWf (f := equivalent a b) h) (porOk (rightWf (f := equivalent b qt) h')
        (pequalOk (iffOk facts wa (b := qt) rfl) rfl)))
  exact applyDisjoined h' (cut (commute h) rule)

private theorem toLiteral (facts : Wrapper.Facts ctx) {a : Term}
    (h : Derives ctx (por p (equivalent a qt))) : Derives ctx (por p (literal a)) := by
  have wt := (Bool.and_eq_true_iff.mp (rightWf h)).1
  have wa := (iffParts (a := a) (b := qt) wt).1
  let f := por (literal x) (pequal (iffTerm x qt) qnil)
  have sourceWf : f.wellFormed ctx.hasArity = true :=
    porOk rfl (pequalOk (iffOk facts (a := x) (b := qt) rfl rfl) rfl)
  have rule : Derives ctx (por (literal a) (pequal (iffTerm a qt) qnil)) :=
    instantiate (theoremMember facts (f := f) (by decide) sourceWf) [("X", a)]
      (by simp [substitutionOk, variableName, termSyntax wa])
      (porOk (pequalOk wa (b := qnil) rfl) (pequalOk wt rfl))
  have neg := cut (commute h) (notBoth facts wt)
  exact commute (cut (commute rule) (commute neg))

private theorem substitute (facts : Wrapper.Facts ctx) {a b : Term}
    (old : Derives ctx (por p (literal b))) (row : Derives ctx (por p (equivalent a b))) :
    Derives ctx (por (literal a) p) :=
  commute (toLiteral facts (transTruth facts row (fromLiteral facts old)))

theorem derives {method : String} {claim : Formula} {premises : List Formula} {extrasNil : Bool}
    (facts : Wrapper.Facts ctx) (checked : sourceOk method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  obtain ⟨_, s, a, b, _, rfl, rfl⟩ := (sourceOk_iff method claim premises extrasNil).mp checked
  cases s with
  | middle l r =>
    have old := children (por l (por (literal b) r)) (by simp [Shape.premises])
    have row := children (por (por l r) (equivalent a b)) (by simp [Shape.premises])
    exact assoc (substitute facts (assoc (disjoinedCommute old)) row)
  | atEnd l =>
    exact substitute facts (children (por l (literal b)) (by simp [Shape.premises]))
      (children (por l (equivalent a b)) (by simp [Shape.premises]))
  | atStart r =>
    exact substitute facts (commute (children (por (literal b) r) (by simp [Shape.premises])))
      (children (por r (equivalent a b)) (by simp [Shape.premises]))
  | singleton p =>
    have row := children (por p (equivalent a b)) (by simp [Shape.premises])
    exact substitute facts (addSide row (children (literal b) (by simp [Shape.premises]))) row

end Silmaril.Milawa.Level4.CCStepLemmas.Proofs
