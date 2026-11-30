module

public import Silmaril.Logic.Temporal.TLA.Smt.RigidEquality.Defs
public import Silmaril.Logic.Consequence.Refutation.Defs
public import Mathlib.Data.List.Forall2
import Batteries.Data.List.Lemmas
import Silmaril.Logic.Temporal.TLA.Smt.Thms
import Silmaril.Logic.Consequence.Resolution.RigidEquality.Thms
import Silmaril.Logic.Smt.Euf.Thms
import Std.Data.String.ToNat

namespace Silmaril.Proofs.Logic.Temporal.TLA.Smt.RigidEquality

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.Smt (Scalar premises ReifiedPremise reifyPremise encodePremiseWith)
open Smt.RigidEquality
open ProofFrontEnd (Interpretation Obligation Proposition)
open DataElab (Valuation)
open Resolution (BindingId)
open Silmaril.Logic.Smt (SE)
open Silmaril.Consequence.Refutation (Unsat)
open Silmaril.Consequence.Resolution (neg)
open Silmaril.Consequence.Resolution.RigidEquality (Holds eq holds_eq)

variable {V : Type}

public theorem symbolIdentity_of_idx {ids : List BindingId} {id : BindingId} {i : Nat}
    (h : ids.idxOf? id = some i) : symbolIdentity ids (symbolName i) = some id := by
  obtain ⟨hi, he, _⟩ := List.idxOf?_eq_some_iff.mp h
  have atIndex : ids[i]? = some id := List.getElem?_eq_some_iff.mpr ⟨hi, he⟩
  simp only [symbolIdentity, symbolName, String.toList_ofList, String.ofList_toList,
    Nat.toNat?_repr, bind, Option.bind, atIndex]

private theorem declared_sort {ids : List BindingId} {i : Nat} (hi : i < ids.length) :
    (symbolDeclarations ids).lookup (symbolName i) = some "U" := by
  have mem : (symbolName i, "U") ∈ symbolDeclarations ids :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have found : ((symbolDeclarations ids).lookup (symbolName i)).isSome :=
    List.lookup_isSome_iff.mpr ⟨_, mem, by simp⟩
  obtain ⟨sort, hs⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨pre, post, split, _⟩ := List.lookup_eq_some_iff.mp hs
  have member : (symbolName i, sort) ∈ symbolDeclarations ids := by simp [split]
  obtain ⟨_, _, eqPair⟩ := List.mem_map.mp member
  have same : "U" = sort := congrArg Prod.snd eqPair
  exact same.symm ▸ hs

private theorem eval_of_declared {s : Scalar} {id : BindingId} (h : declaredId s = some id)
    (model : Interpretation V) (v : Valuation V) : s.eval model v = v.rigid id := by
  cases s with
  | rigid binding =>
    cases binding <;> simp [declaredId] at h
    subst id
    rfl
  | numeral | boolean => simp [declaredId] at h

private theorem holds_atom (ids : List BindingId) (model : Interpretation V) (v : Valuation V)
    {l r : Scalar} {φ : SE} (h : encodeAtom ids l r = some φ) :
    Holds (assignment ids model v) φ ↔ l.eval model v = r.eval model v := by
  simp only [encodeAtom, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨x, hx, i, hi, y, hy, j, hj, rfl⟩ := h
  have dx := declared_sort (List.idxOf?_eq_some_iff.mp hi).1
  have dy := declared_sort (List.idxOf?_eq_some_iff.mp hj).1
  rw [holds_eq _ dx dy, Silmaril.Logic.Smt.Euf.Atom.holds_iff,
    eval_of_declared hx, eval_of_declared hy]
  change ((symbolIdentity ids (symbolName i)).map v.rigid).getD model.booleans.trueValue =
    ((symbolIdentity ids (symbolName j)).map v.rigid).getD model.booleans.trueValue ↔ _
  simp [symbolIdentity_of_idx hi, symbolIdentity_of_idx hj]

private theorem holds_formula (ids : List BindingId) (model : Interpretation V) (v : Valuation V)
    (p : Proposition) (f : Smt.Formula p.term) {φ : SE}
    (h : f.encodeWith (encodeAtom ids) = some φ) :
    p.holds model v ↔ Holds (assignment ids model v) φ :=
  Smt.holds_encodeWith model v (holds_atom ids model v) p f h

private theorem reified_sources {ps : List Proposition} {inputs : List ReifiedPremise}
    (reified : ps.zipIdx.mapM reifyPremise = .ok inputs) : ps = inputs.map (·.1) := by
  have pairs := (List.mapM_eq_ok_iff_forall₂.mp reified).imp
    (S := fun (input : Proposition × Nat) (form : ReifiedPremise) => input.1 = form.1)
    (fun input form h => by
      unfold reifyPremise at h
      split at h <;> cases h
      rfl)
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff,
    ← List.zipIdx_map_fst 0 ps, List.forall₂_map_left_iff]
  exact pairs

private theorem holds_premises (ids : List BindingId) (model : Interpretation V) (v : Valuation V)
    {ps : List Proposition} {inputs : List ReifiedPremise} {encoded : List SE}
    (reified : ps.zipIdx.mapM reifyPremise = .ok inputs)
    (translated : inputs.zipIdx.mapM (encodePremiseWith (encodeAtom ids)) = .ok encoded) :
    List.Forall₂ (fun p φ => p.holds model v ↔ Holds (assignment ids model v) φ) ps encoded := by
  rw [reified_sources reified, ← List.zipIdx_map_fst 0 inputs, List.map_map,
    List.forall₂_map_left_iff]
  apply (List.mapM_eq_ok_iff_forall₂.mp translated).imp
  intro input φ h
  unfold encodePremiseWith at h
  split at h
  · cases h
    exact holds_formula ids model v input.1.1 input.1.2 (by assumption)
  · contradiction

public theorem preserves_assertions {obligation : Obligation} {problem : Problem}
    (h : encode obligation = .ok problem) (model : Interpretation V) (v : Valuation V) :
    let smt := assignment problem.ids model v
    List.Forall₂ (fun p φ => p.holds model v ↔ Holds smt φ) (premises obligation) problem.premises ∧
      (¬ obligation.goal.holds model v ↔ Holds smt (neg problem.goal)) := by
  cases hi : (premises obligation).zipIdx.mapM reifyPremise with
  | error e => simp [encode, hi, bind, Except.bind] at h
  | ok inputs =>
    cases hf : Smt.Formula.reify obligation.goal.term with
    | none => simp [encode, hi, hf, bind, Except.bind] at h
    | some formula =>
      let ids := identities (inputs.flatMap (·.2.atoms) ++ formula.atoms)
      cases he : inputs.zipIdx.mapM (encodePremiseWith (encodeAtom ids)) with
      | error e =>
        dsimp only [ids] at he
        simp [encode, hi, hf, bind, Except.bind, he] at h
      | ok encoded =>
        dsimp only [ids] at he
        cases hg : formula.encodeWith (encodeAtom ids) with
        | none =>
          dsimp only [ids] at hg
          simp [encode, hi, hf, bind, Except.bind, he, hg] at h
        | some goal =>
          dsimp only [ids] at hg
          have same : ⟨ids, encoded, goal⟩ = problem := by
            simpa [encode, hi, hf, bind, Except.bind, he, hg] using h
          subst problem
          exact ⟨holds_premises ids model v hi he,
            (holds_formula ids model v _ formula hg).not⟩

private theorem true_of_corresponding {α β : Type} {P : α → Prop} {Q : β → Prop}
    {ps : List α} {qs : List β} (h : List.Forall₂ (fun p q => P p ↔ Q q) ps qs)
    (hp : ∀ p ∈ ps, P p) : ∀ q ∈ qs, Q q := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    simp only [List.forall_mem_cons] at hp ⊢
    exact ⟨head.mp hp.1, ih hp.2⟩

public theorem valid_of_refutes {obligation : Obligation} {problem : Problem}
    (encoded : encode obligation = .ok problem)
    (refutes : Unsat (Holds (decls := problem.declarations)) problem.assertions)
    (model : Interpretation V) : obligation.Valid model := by
  intro v assumptions locals
  have truePremises : ∀ p ∈ premises obligation, p.holds model v := by
    simp only [premises, List.mem_append, List.mem_map]
    rintro _ (⟨fact, hf, rfl⟩ | ⟨hyp, hh, rfl⟩)
    · exact assumptions fact hf
    · exact locals hyp hh
  obtain ⟨preservesPremises, preservesGoal⟩ := preserves_assertions encoded model v
  by_contra falseGoal
  apply refutes (assignment problem.ids model v)
  intro φ hφ
  rcases List.mem_append.mp hφ with hφ | goal
  · exact true_of_corresponding preservesPremises truePremises φ hφ
  · obtain rfl := List.mem_singleton.mp goal
    exact preservesGoal.mp falseGoal

end Silmaril.Proofs.Logic.Temporal.TLA.Smt.RigidEquality
