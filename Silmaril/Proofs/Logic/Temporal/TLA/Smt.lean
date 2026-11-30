module

public import Silmaril.Logic.Temporal.TLA.Smt.Defs
public import Silmaril.Logic.Consequence.Refutation.Defs
import Std.Data.String.ToNat

/-! Soundness of the Boolean/equality reduction. -/

namespace Silmaril.Proofs.Logic.Temporal.TLA.Smt

open Silmaril.Logic.Temporal.TLA.Smt
open Silmaril.Logic.Temporal.TLA.DataElab
open Silmaril.Logic.Temporal.TLA.ProofFrontEnd (Interpretation Obligation Proposition noPrimitives)
open Silmaril.Logic.Smt (SE)
open Silmaril.Consequence.Refutation (Unsat)
open Silmaril.Consequence.Resolution (Holds mkAnd mkOr neg)

universe u
variable {V : Type u}

private abbrev noExternal : ExternalInterpretation V noPrimitives :=
  fun _ _ admitted => nomatch admitted

private noncomputable abbrev evalTerm (model : Interpretation V) (v : Valuation V)
    (t : Term noPrimitives) : V :=
  t.eval model.operations model.booleans noExternal v
    (fun _ => model.operations.enum [])

private theorem eval_scalar (model : Interpretation V) (v : Valuation V) (s : Scalar) :
    evalTerm model v s.term = s.eval model v := by
  cases s <;> rfl

private def atomValuation (model : Interpretation V) (v : Valuation V)
    (atoms : List Atom) : SE → Prop
  | .list _ => False
  | .atom name => match name.toList with
    | 'p' :: digits => match (String.ofList digits).toNat?.bind (atoms[·]?) with
      | some (l, r) => l.eval model v = r.eval model v
      | none => False
    | _ => False

private theorem holds_atom {atoms : List Atom} {l r : Scalar} {i : Nat}
    (model : Interpretation V) (v : Valuation V) (h : atoms.idxOf? (l, r) = some i) :
    Holds (atomValuation model v atoms) (.atom (atomName i)) ↔
      l.eval model v = r.eval model v := by
  obtain ⟨hi, he, _⟩ := List.idxOf?_eq_some_iff.mp h
  have atIndex : atoms[i]? = some (l, r) := List.getElem?_eq_some_iff.mpr ⟨hi, he⟩
  have notTrue : atomName i ≠ "true" := fun h => by
    simpa [atomName, String.toList_ofList] using congrArg String.toList h
  have notFalse : atomName i ≠ "false" := fun h => by
    simpa [atomName, String.toList_ofList] using congrArg String.toList h
  have holds : Holds (atomValuation model v atoms) (.atom (atomName i)) =
      atomValuation model v atoms (.atom (atomName i)) := by
    unfold Holds
    split
    · rename_i h
      exact False.elim (notTrue (SE.atom.inj h))
    · rename_i h
      exact False.elim (notFalse (SE.atom.inj h))
    all_goals first | contradiction | rfl
  rw [holds]
  simp only [atomValuation, atomName, String.toList_ofList, ← Nat.toList_repr,
    String.ofList_toList,
    Nat.toNat?_repr, Option.bind, atIndex]

private theorem ofProp_eq_true (B : Booleans V) (p : Prop) :
    B.ofProp p = B.trueValue ↔ p := by
  have distinct : B.trueValue ≠ B.falseValue := fun h =>
    B.not_holds_false (h ▸ B.holds_true)
  classical
  by_cases hp : p <;> simp [Booleans.ofProp, hp, Ne.symm distinct]

open Classical in
private theorem eval_not (B : Booleans V) (p : Prop) :
    (if B.IsBoolean (B.ofProp p) then B.ofProp (¬B.holds (B.ofProp p))
      else B.invalid .negation [B.ofProp p]) = B.ofProp (¬p) := by
  classical
  have defined : B.IsBoolean (B.ofProp p) := by
    by_cases p <;> simp [Booleans.ofProp, Booleans.IsBoolean, *]
  rw [ite_eq_left defined, B.holds_ofProp]

private theorem eval_binary (op : Logic) (B : Booleans V) (p q : Prop) :
    op.eval B (B.ofProp p) (B.ofProp q) = B.ofProp (op.holds p q) := by
  classical
  have distinct : B.trueValue ≠ B.falseValue := fun h =>
    B.not_holds_false (h ▸ B.holds_true)
  cases op <;> by_cases p <;> by_cases q <;>
    simp [Logic.eval, Logic.holds, Booleans.IsBoolean, Booleans.ofProp,
      B.holds_true, B.not_holds_false, Ne.symm distinct, *]

private theorem holds_not (a : SE → Prop) (p : SE) : Holds a (neg p) ↔ ¬ Holds a p := Iff.rfl

private theorem holds_and (a : SE → Prop) (p q : SE) :
    Holds a (mkAnd [p, q]) ↔ Holds a p ∧ Holds a q := by
  change Holds a p ∧ (Holds a q ∧ True) ↔ _
  simp

private theorem holds_or (a : SE → Prop) (p q : SE) :
    Holds a (mkOr [p, q]) ↔ Holds a p ∨ Holds a q := by
  change Holds a p ∨ (Holds a q ∨ False) ↔ _
  simp

open Classical in
private theorem eval_encode (model : Interpretation V) (v : Valuation V)
    {atom : Scalar → Scalar → Option SE} {denote : SE → Prop}
    (atomHolds : ∀ {l r φ}, atom l r = some φ →
      (Holds denote φ ↔ l.eval model v = r.eval model v))
    {t : Term noPrimitives} (f : Formula t) {φ : SE} (h : f.encodeWith atom = some φ) :
    evalTerm model v t = model.booleans.ofProp (Holds denote φ) := by
  induction f generalizing φ with
  | boolean b =>
    cases b <;> cases h <;> simp [Term.eval, Holds]
  | eq negated l r =>
    cases ha : atom l r with
    | none => simp [Formula.encodeWith, ha] at h
    | some ψ =>
      cases negated <;> simp [Formula.encodeWith, ha, Option.bind] at h <;> subst φ <;>
        simp [Term.eval, holds_not, eval_scalar, atomHolds ha]
  | @not t f ih =>
    cases hs : f.encodeWith atom with
    | none => simp [Formula.encodeWith, hs] at h
    | some ψ =>
      simp [Formula.encodeWith, hs] at h
      subst φ
      rw [holds_not]
      let evaluate (value : V) := if model.booleans.IsBoolean value then
        model.booleans.ofProp (¬model.booleans.holds value)
        else model.booleans.invalid .negation [value]
      change evaluate (evalTerm model v t) = _
      rw [ih hs]
      exact eval_not _ _
  | and l r ihl ihr =>
    cases hl : l.encodeWith atom <;> cases hr : r.encodeWith atom <;>
      simp [Formula.encodeWith, hl, hr, Option.bind] at h
    subst φ
    rw [holds_and]
    simp only [Term.eval, ihl hl, ihr hr, eval_binary, Logic.holds]
  | or l r ihl ihr =>
    cases hl : l.encodeWith atom <;> cases hr : r.encodeWith atom <;>
      simp [Formula.encodeWith, hl, hr, Option.bind] at h
    subst φ
    rw [holds_or]
    simp only [Term.eval, ihl hl, ihr hr, eval_binary, Logic.holds]

public theorem holds_encodeWith (model : Interpretation V) (v : Valuation V)
    {atom : Scalar → Scalar → Option SE} {denote : SE → Prop}
    (atomHolds : ∀ {l r φ}, atom l r = some φ →
      (Holds denote φ ↔ l.eval model v = r.eval model v))
    (p : Proposition) (f : Formula p.term) {φ : SE} (h : f.encodeWith atom = some φ) :
    p.holds model v ↔ Holds denote φ := by
  change evalTerm model v p.term = model.booleans.trueValue ↔ _
  rw [eval_encode model v atomHolds f h, ofProp_eq_true]

private theorem holds_encode (model : Interpretation V) (v : Valuation V)
    {atoms : List Atom} (p : Proposition) (f : Formula p.term) {φ : SE}
    (h : f.encode atoms = some φ) :
    p.holds model v ↔ Holds (atomValuation model v atoms) φ := by
  apply holds_encodeWith model v (atom := encodeAtom atoms) (p := p) (f := f) (h := h)
  intro l r ψ hp
  cases hi : atoms.idxOf? (l, r) with
  | none => simp [encodeAtom, hi] at hp
  | some i =>
    simp [encodeAtom, hi] at hp
    subst ψ
    exact holds_atom model v hi

private theorem mem_of_mapM_ok {α β ε : Type} {xs : List α} {ys : List β} {f : α → Except ε β}
    (h : xs.mapM f = .ok ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases h; simp at hy
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i z hz
      split at h
      · cases h
      · rename_i zs hzs
        cases h
        rcases List.mem_cons.1 hy with rfl | hmem
        · exact ⟨x, List.mem_cons_self, hz⟩
        · obtain ⟨a, ha, hf⟩ := ih hzs hmem
          exact ⟨a, List.mem_cons_of_mem _ ha, hf⟩

private theorem holds_premises (model : Interpretation V) (v : Valuation V)
    {ps : List Proposition} {inputs : List ReifiedPremise} {atoms : List Atom} {encoded : List SE}
    (reified : ps.zipIdx.mapM reifyPremise = .ok inputs)
    (translated : inputs.zipIdx.mapM (encodePremise atoms) = .ok encoded)
    (hp : ∀ p ∈ ps, p.holds model v) :
    ∀ φ ∈ encoded, Holds (atomValuation model v atoms) φ := by
  intro φ hφ
  obtain ⟨⟨input, i⟩, hm, hs⟩ := mem_of_mapM_ok translated hφ
  obtain ⟨⟨p, j⟩, hpj, hf⟩ := mem_of_mapM_ok reified (List.fst_mem_of_mem_zipIdx hm)
  have trueP := hp p (List.fst_mem_of_mem_zipIdx hpj)
  cases hr : Formula.reify p.term with
  | none => simp [reifyPremise, hr] at hf
  | some f =>
    have eq : ⟨p, f⟩ = input := by simpa [reifyPremise, hr] using hf
    subst input
    cases ht : f.encodeWith (encodeAtom atoms) with
    | none => simp [encodePremise, encodePremiseWith, ht] at hs
    | some form =>
      have eq : form = φ := by simpa [encodePremise, encodePremiseWith, ht] using hs
      subst φ
      exact (holds_encode model v p f ht).1 trueP

public theorem valid_of_refutes {obligation : Obligation} {problem : Problem}
    (h : encode obligation = .ok problem)
    (refutes : Unsat Holds problem.assertions)
    (model : Interpretation V) : obligation.Valid model := by
  intro v assumptions locals
  have truePremises : ∀ p ∈ premises obligation, p.holds model v := by
    intro p hp
    rcases List.mem_append.1 hp with hm | hl
    · obtain ⟨fact, hf, rfl⟩ := List.mem_map.1 hm
      exact assumptions fact hf
    · obtain ⟨hyp, hh, rfl⟩ := List.mem_map.1 hl
      exact locals hyp hh
  cases hi : (premises obligation).zipIdx.mapM reifyPremise with
  | error e => simp [encode, hi, bind, Except.bind] at h
  | ok inputs =>
    cases hf : Formula.reify obligation.goal.term with
    | none => simp [encode, hi, hf, bind, Except.bind] at h
    | some formula =>
      let atoms := (inputs.flatMap (·.2.atoms) ++ formula.atoms).eraseDups
      cases he : inputs.zipIdx.mapM (encodePremise atoms) with
      | error e =>
        dsimp only [atoms] at he
        simp [encode, hi, hf, bind, Except.bind, he] at h
      | ok encoded =>
        dsimp only [atoms] at he
        cases hg : formula.encode atoms with
        | none =>
          dsimp only [atoms] at hg
          simp [encode, hi, hf, bind, Except.bind, he, hg] at h
        | some goal =>
          dsimp only [atoms] at hg
          have eq : ⟨atoms, encoded, goal⟩ = problem := by
            simpa [encode, hi, hf, bind, Except.bind, he, hg] using h
          subst problem
          by_contra falseGoal
          apply refutes (atomValuation model v atoms)
          intro φ hφ
          rcases List.mem_append.1 hφ with hp | hg'
          · exact holds_premises model v hi he truePremises φ hp
          · obtain rfl := List.mem_singleton.1 hg'
            exact (holds_not _ _).2 fun h => falseGoal ((holds_encode model v _ formula hg).2 h)

end Silmaril.Proofs.Logic.Temporal.TLA.Smt
