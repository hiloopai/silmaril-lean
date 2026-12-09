module

public import Silmaril.Logic.Milawa.Level4.ReplaceLiteral.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.ReplaceLiteral.Proofs

open Formula (pequal pnot por)
open Level1 (Derives)
open Silmaril.Milawa.Level4.Proofs.Propositional

theorem sourceOk_iff (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk method claim premises extrasNil = true ↔ SourceGuard method claim premises extrasNil := by
  constructor
  · intro accepted
    obtain ⟨extra, matchOk⟩ := Bool.and_eq_true_iff.mp accepted
    clear accepted
    refine ⟨extra, ?_⟩
    split at matchOk
    · rename_i a p premise lhs b
      obtain ⟨tag, eq⟩ := Bool.and_eq_true_iff.mp matchOk
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true eq
      exact ⟨a, b, p, .inl ⟨tag, rfl, rfl⟩⟩
    · rename_i a p q premise lhs b
      obtain ⟨tag, eq⟩ := Bool.and_eq_true_iff.mp matchOk
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true eq
      exact ⟨a, b, p, .inr ⟨q, tag, rfl, rfl⟩⟩
    · contradiction
  · rintro ⟨extra, a, b, p, matched⟩
    rcases matched with ⟨tag, rfl, rfl⟩ | ⟨q, tag, rfl, rfl⟩ <;>
      simp [sourceOk, literal, Object.nil, extra, tag]

private theorem replace {ctx : Context} {a b : Term} {p : Formula}
    (facts : Wrapper.Facts ctx) (branch : Derives ctx (por p (literal b)))
    (equal : Derives ctx (pequal a b)) : Derives ctx (por p (literal a)) := by
  let source := Wrapper.substituteIntoNotPequalTheorem
  let sigma : Substitution := [("X", b), ("Y", .quote .nil), ("Z", a)]
  let implication := por (pequal b (.quote .nil)) (por (pnot (pequal a b)) (literal a))
  have member : source ∈ ctx.theorems :=
    facts.theorems _ (by simp [source, Wrapper.requiredTheorems])
  have sourceSyn : source.syntaxOk = true := by decide
  have sourceWf : source.wellFormed ctx.hasArity = true := by
    simp [source, Wrapper.substituteIntoNotPequalTheorem, Formula.wellFormed,
      Term.wellFormed, variableName]
  have proof : Derives ctx source :=
    .step (method := .theorem) (premises := []) (extras := .none)
      (by simp [Level1.step, member, sourceSyn, sourceWf]) (by simp)
  have ⟨aw, bw⟩ := Bool.and_eq_true_iff.mp (Level1.derives_wellFormed equal)
  have ⟨asyn, bsyn⟩ := Bool.and_eq_true_iff.mp (syntaxOk equal)
  have instanceWf : implication.wellFormed ctx.hasArity = true := by
    simp [implication, Formula.wellFormed, literal, Term.wellFormed, aw, bw]
  have instanceSyn : implication.syntaxOk = true := by
    simp [implication, Formula.syntaxOk, Formula.wellFormed, literal, Term.wellFormed, asyn, bsyn]
  have substOk : substitutionOk sigma = true := by
    simp [sigma, substitutionOk, variableName, Term.syntaxOk, Term.wellFormed, asyn, bsyn]
  have substitute : source.substitute sigma = implication := rfl
  have instanceProof : Derives ctx implication :=
    .step (method := .instantiation) (premises := [source]) (extras := .substitution sigma)
      (by simp [Level1.step, instanceWf, instanceSyn, substOk, substitute])
      (fun f mem => (List.mem_singleton.mp mem).symm ▸ proof)
  have pw : p.wellFormed ctx.hasArity = true :=
    (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed branch)).1
  have ps : p.syntaxOk = true := (Bool.and_eq_true_iff.mp (syntaxOk branch)).1
  exact applyDisjoined (expand pw ps equal)
    (applyDisjoinedNegative branch (expand pw ps instanceProof))

theorem derives {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool}
    (facts : Wrapper.Facts ctx) (accepted : sourceOk method claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Derives ctx child) : Derives ctx claim := by
  obtain ⟨_, a, b, p, shape⟩ := (sourceOk_iff method claim premises extrasNil).mp accepted
  rcases shape with ⟨_, rfl, rfl⟩ | ⟨q, _, rfl, rfl⟩
  · exact commute (replace facts (children (por p (literal b)) (by simp))
      (children (pequal a b) (by simp)))
  · have h := children (por p (por (literal b) q)) (by simp)
    exact assoc (commute (replace facts (assoc (disjoinedCommute h)) (children _ (by simp))))

end Silmaril.Milawa.Level4.ReplaceLiteral.Proofs
