module

import Silmaril.Logic.Smt.DPLLT.Calculus.Search.Thms
import Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Thms
import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Background
import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Example.Thms
meta import Silmaril.Logic.Smt.DPLLT.Calculus.Search.Defs
meta import Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Defs
meta import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Example.Thms

namespace Silmaril.Logic.Smt.DPLLT.Calculus.UfliaTests

open Silmaril.Logic.Smt.NelsonOppen.UfliaBridge

private abbrev atoms : AtomMap RefutationExample.signature := ⟨#[RefutationExample.assertion]⟩
private abbrev positive : Literal atoms := ⟨⟨0, by decide⟩, true⟩
private abbrev cnf : Problem atoms := [[positive]]

private instance : DecidableEq (Literal atoms) := fun ⟨i, p⟩ ⟨j, q⟩ =>
  decidable_of_iff (i = j ∧ p = q) (by simp)

-- The translation keeps order and multiplicity, including built-in negation.
example : Trail.toUflia [opposite positive, positive, opposite positive] =
    let negated : Uflia.Formula RefutationExample.signature :=
      .app .not (fun _ => RefutationExample.assertion)
    [negated, RefutationExample.assertion, negated] := rfl

private def evidence (σ : Trail atoms) : Option (RefutationExample.ProofEvidence σ.toUflia) :=
  if h : σ = [positive] then some (h.symm ▸ RefutationExample.evidence) else none

private def oracle : TheoryOracle atoms :=
  TheoryOracle.ofUfliaRefutations RefutationExample.checker evidence

private theorem rootStep :
    Search.step cnf [] = .unit [positive] positive List.mem_cons_self (by decide) := rfl

private theorem leafTotal : Total ([positive] : Trail atoms) := by
  intro i
  rw [show i = positive.atom from @Subsingleton.elim (Fin 1) inferInstance i positive.atom]
  decide

private theorem leafClear : ∀ C ∈ cnf, ¬ Falsifies [positive] C := by
  intro C hC
  have : C = [positive] := List.mem_singleton.mp hC
  subst C
  decide

private theorem leafStep :
    Search.step cnf [positive] = .leaf leafTotal leafClear := rfl

-- The Boolean search reaches just one query. Its accepted receipt uses the fixture's
-- pointwise proof so the full matrix enumeration is unnecessary here.
theorem mixedSearchUnsat : Search.IsUnsat (Search.solve oracle cnf) := by
  apply Search.solve_unsat_iff.mpr
  intro leaf live
  cases live with
  | here live => simp [rootStep, Search.Step.isLeaf] at live
  | descend next live =>
    simp [rootStep, Search.Step.children] at next
    cases next
    cases live with
    | here _ =>
      exact TheoryOracle.ofUfliaRefutations_refutes (by simp [evidence]) RefutationExample.accepted
    | descend next _ => simp [leafStep, Search.Step.children] at next

theorem mixedCnfUnsat : (recompose atoms cnf).Unsat := by
  have verdict := mixedSearchUnsat
  cases h : Search.solve oracle cnf with
  | none => simp [Search.IsUnsat, h] at verdict
  | some answer =>
    have outcome : answer.val = .unsat := by
      simpa [Search.IsUnsat, h] using verdict
    exact (outcome ▸ answer.property).unsat

#guard (Search.solve (TheoryOracle.ofUfliaRefutations RefutationExample.checker (fun _ => none))
  cnf).isNone
#guard (oracle [opposite positive]).isNone

open Silmaril.Logic.Institution.Examples Silmaril.Logic.Smt.NelsonOppen

-- Count the matrix bits without running the enumeration of all 2^40 matrices.
#guard (Arrangement.pairs (purify (mixedInput [RefutationExample.assertion])).scope).length == 40

private def falseAtom : Uflia.Formula RefutationExample.signature := Uflia.Term.boolean false
private def reducedAtoms : AtomMap RefutationExample.signature := ⟨#[falseAtom]⟩
private def reducedPositive : Literal reducedAtoms := ⟨⟨0, by decide⟩, true⟩

private abbrev reducedRight := builtinLanguage Unit
private abbrev reducedTheory : Set (FOL.Sentence reducedRight.toFOL) := {boolDistinctSentence Unit}

private theorem reducedValid : ValidBuiltinTheory reducedTheory := by
  intro C φ h
  obtain rfl : φ = boolDistinctSentence Unit := h
  exact holds_boolDistinctSentence C

private def reducedChecker :=
  UfliaBridge.refutationChecker (A := RefutationExample.signature) reducedValid
    (fun _ => RefutationExample.proofChecker) (fun _ => RefutationExample.proofChecker)

private abbrev reduced := purifyProblem (mixedInput [falseAtom])
private abbrev trueValue : Fiber reduced.scope .bool := ⟨⟨0, by decide⟩, rfl⟩
private abbrev falseValue : Fiber reduced.scope .bool := ⟨⟨1, by decide⟩, rfl⟩

private theorem reducedLeftConflict (a : Arrangement reduced.scope)
    (diff : a.equal falseValue trueValue ≠ true)
    (sat : SideSat ∅ _ (a.augment reduced.problem.1)) : False := by
  obtain ⟨M, ρ, _, h⟩ := sat
  let _ : DecidableEq (ufLanguage RefutationExample.signature).toFOL.S :=
    inferInstanceAs (DecidableEq (Uflia.SortCode Unit))
  have realized := (Arrangement.holds_formula_iff (Sg := (ufLanguage RefutationExample.signature).toFOL)
    a).mp (h _ List.mem_cons_self)
  exact diff ((realized _ falseValue trueValue).mpr
    (h _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private theorem reducedRightConflict (a : Arrangement reduced.scope)
    (same : a.equal falseValue trueValue = true)
    (sat : SideSat reducedTheory _ (a.augment reduced.problem.2)) : False := by
  obtain ⟨M, ρ, hT, h⟩ := sat
  let _ : DecidableEq reducedRight.toFOL.S := inferInstanceAs (DecidableEq (Uflia.SortCode Unit))
  have realized := (Arrangement.holds_formula_iff (Sg := reducedRight.toFOL) a).mp
    (h _ List.mem_cons_self)
  have hFalse := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hTrue := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have distinct : (boolDistinctSentence Unit).Holds M := hT _ rfl
  apply distinct
  have eq := hFalse.symm.trans (((realized _ falseValue trueValue).mp same).trans hTrue)
  let literal (b : Bool) (args : ∀ i : Fin 0, M.carrier (i.elim0 : Uflia.SortCode Unit)) :=
    M.op (.boolean b) args
  change literal false _ = literal true _ at eq ⊢
  convert eq using 2 <;> congr 1 <;> funext i <;> exact i.elim0

private def reducedEvidence : Evidence (A := RefutationExample.signature)
    (fun Δ Φ => PLift (¬ SideSat ∅ Δ Φ))
    (fun Δ Ψ => PLift (¬ SideSat reducedTheory Δ Ψ)) [falseAtom] := fun a =>
  if same : a.equal falseValue trueValue = true then some (.inr ⟨reducedRightConflict a same⟩)
  else some (.inl ⟨reducedLeftConflict a same⟩)

private instance : DecidableEq (Literal reducedAtoms) := fun ⟨i, p⟩ ⟨j, q⟩ =>
  decidable_of_iff (i = j ∧ p = q) (by simp)

private def reducedOracle (supply : Bool) : TheoryOracle reducedAtoms :=
  TheoryOracle.ofUfliaRefutations reducedChecker fun σ =>
    if h : σ = [reducedPositive] then
      if supply then some (h.symm ▸ reducedEvidence) else some (fun _ => none)
    else none

-- The reduced checker visits at most 2^4 candidate matrices and runs in the executable search.
#guard (Arrangement.pairs reduced.scope).length == 4
#guard (match Search.solve (reducedOracle true) [[reducedPositive]] with
  | some ⟨.unsat, _⟩ => true
  | _ => false)
#guard (Search.solve (reducedOracle false) [[reducedPositive]]).isNone

/-- info: 'Silmaril.Logic.Smt.DPLLT.Trail.holds_toUflia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Trail.holds_toUflia

/-- info: 'Silmaril.Logic.Smt.DPLLT.Calculus.TheoryOracle.ofUfliaRefutations_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TheoryOracle.ofUfliaRefutations_refutes

/-- info: '_private.Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Tests.0.Silmaril.Logic.Smt.DPLLT.Calculus.UfliaTests.mixedSearchUnsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedSearchUnsat

/-- info: '_private.Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Tests.0.Silmaril.Logic.Smt.DPLLT.Calculus.UfliaTests.mixedCnfUnsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedCnfUnsat

end Silmaril.Logic.Smt.DPLLT.Calculus.UfliaTests
