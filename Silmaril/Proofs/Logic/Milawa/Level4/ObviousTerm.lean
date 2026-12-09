module

public import Silmaril.Logic.Milawa.Level4.ObviousTerm.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.BuilderSupport
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.ObviousTerm.Proofs

open AuxSplit (Branches ifTerm literal notTerm)
open Formula (pequal por)
open Level1 (Derives)
open Level4.Proofs.BuilderSupport
open Level4.Proofs.Propositional

theorem obvious_iff (t : Term) : obvious t = true ↔ Obvious t := by
  cases t with
  | quote value => simp [obvious, Obvious, negationsOfNil, notTerm, nilBranch, ifTerm, reflexiveNil]
  | var _ => simp [obvious, Obvious]
  | call _ _ => simp [obvious, Obvious]
  | lambda _ _ _ => simp [obvious, Obvious]

theorem sourceOk_iff (ctx : Context) (method : String) (claim : Formula)
    (premises : List Formula) (extrasNil : Bool) :
    sourceOk ctx method claim premises extrasNil = true ↔ SourceGuard ctx method claim premises extrasNil := by
  constructor
  · intro h
    obtain ⟨header, accepted⟩ := Bool.and_eq_true_iff.mp h
    have ⟨tag, extra⟩ := Bool.and_eq_true_iff.mp header
    clear h
    split at accepted
    · rename_i t
      have ⟨wf, found⟩ := Bool.and_eq_true_iff.mp accepted
      exact ⟨eq_of_beq tag, extra, rfl, t, rfl, wf, (obvious_iff t).mp found⟩
    · contradiction
  · rintro ⟨rfl, extra, rfl, t, rfl, wf, h⟩
    simp [sourceOk, literal, Object.nil, extra, wf, (obvious_iff t).mpr h]

variable {ctx : Context}

local notation "x" => Term.var "X"
local notation "y" => Term.var "Y"
local notation "z" => Term.var "Z"
local notation "qnil" => Term.quote Object.nil
local notation "qt" => Term.quote Object.truth

private theorem nilReflexive (facts : Wrapper.Facts ctx) : Derives ctx (pequal qnil qnil) :=
  instantiate (axiomMember facts (f := pequal x x) (by decide) rfl)
    [("X", qnil)] rfl rfl

private theorem notNil (facts : Wrapper.Facts ctx) : Derives ctx (pequal (notTerm qnil) qt) := by
  let f := por (literal x) (pequal (notTerm x) qt)
  have wf : f.wellFormed ctx.hasArity = true := by
    simp [f, literal, notTerm, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed,
      Arguments.length, facts.notArity, functionName, variableName]
  have rule : Derives ctx (por (literal qnil) (pequal (notTerm qnil) qt)) :=
    instantiate (theoremMember facts (f := f) (by decide) wf) [("X", qnil)] rfl
      (by
        change (por (literal qnil) (pequal (notTerm qnil) qt)).wellFormed ctx.hasArity = true
        simp [literal, notTerm, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed,
          Arguments.length, facts.notArity, functionName])
  exact applyImplication (nilReflexive facts) rule

private theorem ifNil (facts : Wrapper.Facts ctx) : Derives ctx (pequal nilBranch qt) := by
  let f := pequal (ifTerm ⟨qnil, y, z⟩) z
  have wf : f.wellFormed ctx.hasArity = true := by
    simp [f, ifTerm, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed, Arguments.length,
      facts.ifArity, functionName, variableName]
  exact instantiate (theoremMember facts (f := f) (by decide) wf) [("Y", qnil), ("Z", qt)] rfl
    (by
      change (pequal nilBranch qt).wellFormed ctx.hasArity = true
      simp [nilBranch, ifTerm, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed,
        Arguments.length, facts.ifArity, functionName])

private theorem binaryReflexivity (facts : Wrapper.Facts ctx) {name : String}
    (legal : functionName name = true) (arity : ctx.hasArity name 2 = true)
    (mem : pequal (.call name (.cons x (.cons x .nil))) qt ∈ Wrapper.requiredTheorems) :
    Derives ctx (pequal (reflexiveNil name) qt) :=
  instantiate (theoremMember facts mem (pequalOk (binaryOk legal arity rfl rfl) rfl))
    [("X", qnil)] rfl (pequalOk (binaryOk legal arity rfl rfl) rfl)

private theorem fromTruth (facts : Wrapper.Facts ctx) {t : Term} (h : Derives ctx (pequal t qt)) :
    Derives ctx (literal t) :=
  applyImplication h (notBoth facts (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).1)

theorem derives {method : String} {claim : Formula} {premises : List Formula} {extrasNil : Bool}
    (facts : Wrapper.Facts ctx) (checked : sourceOk ctx method claim premises extrasNil = true) :
    Derives ctx claim := by
  obtain ⟨_, _, _, t, rfl, _, hit⟩ := (sourceOk_iff ctx method claim premises extrasNil).mp checked
  rcases hit with ⟨value, rfl, nonNil⟩ | mem
  · exact quoteNe facts nonNil
  · simp only [negationsOfNil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact fromTruth facts (notNil facts)
    · exact fromTruth facts (ifNil facts)
    · exact fromTruth facts (binaryReflexivity facts rfl facts.equalArity (by decide))
    · exact fromTruth facts (binaryReflexivity facts rfl facts.iffArity (by decide))

end Silmaril.Milawa.Level4.ObviousTerm.Proofs
