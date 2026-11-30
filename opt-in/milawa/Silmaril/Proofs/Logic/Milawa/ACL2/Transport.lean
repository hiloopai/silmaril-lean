module

public import Silmaril.Logic.Milawa.ACL2.Defs
import Silmaril.Proofs.Logic.Milawa.ACL2.Translation

public section

namespace Silmaril.Milawa.ACL2Bridge.Proofs

open Silmaril.Logic
open ACL2 (Signature Model)

variable {S : Signature} {scope : Scope} {M : Model S} {interpret : Interpretation}
variable {valuation : Valuation} {env : Fin scope.names.length → M.primitives.Value}

theorem quote_read {x : Object} {q : Quotation} (h : Quotation.read x = some q) :
    q.object = x := by
  induction x generalizing q with
  | symbol name =>
    simp only [Quotation.read] at h
    split at h
    · rename_i hn
      cases h
      simp [Quotation.object, Object.nil, hn]
    · split at h
      · rename_i hn
        cases h
        simp [Quotation.object, hn]
      · contradiction
  | nat => contradiction
  | cons x y ihx ihy =>
    cases hx : Quotation.read x <;> cases hy : Quotation.read y <;>
      simp [Quotation.read, hx, hy] at h
    subst q
    simp [Quotation.object, ihx hx, ihy hy]

theorem quote_embeds (c : Correspondence M interpret) (q : Quotation) :
    c.embed q.object = q.denote M.primitives := by
  induction q <;> simp_all [Quotation.object, Quotation.denote, c.nil, c.truth, c.cons]

mutual
  theorem check_term (c : Correspondence M interpret)
      (agree : ∀ i, env i = c.embed (valuation scope.names[i])) (source : Term)
      {target : ScopedTerm S scope.names.length} (h : checkTerm S scope source = some target) :
      target.denote M env = c.embed (source.eval interpret valuation) := by
    cases source with
    | var name =>
      cases hi : scope.names.finIdxOf? name with
      | none => simp [checkTerm, hi] at h
      | some i =>
        by_cases hn : variableName name = true <;> simp [checkTerm, hi, hn] at h
        subst target
        rw [ScopedTerm.denote, agree i, (List.finIdxOf?_eq_some_iff.mp hi).1, Term.eval]
    | quote x =>
      cases hq : Quotation.read x <;> simp [checkTerm, hq] at h
      subst target
      rw [ScopedTerm.denote, ← quote_embeds c, quote_read hq, Term.eval]
    | call name args =>
      by_cases ha : allowedCall name = true <;> simp [checkTerm, ha] at h
      by_cases hn : S.arity (callName name) = some args.length <;> simp [hn] at h
      cases hs : checkArgs S scope args <;> simp [hs] at h
      subst target
      obtain ⟨values, heval, hdenote⟩ := check_args c agree args hs
      rw [ScopedTerm.denote, Term.eval, heval, c.call ha hn, funext hdenote]

  theorem check_args (c : Correspondence M interpret)
      (agree : ∀ i, env i = c.embed (valuation scope.names[i])) (source : Arguments)
      {target : Fin source.length → ScopedTerm S scope.names.length}
      (h : checkArgs S scope source = some target) :
      ∃ values : Fin source.length → Object,
        Term.evalArgs interpret valuation source = List.ofFn values ∧
        ∀ i, (target i).denote M env = c.embed (values i) := by
    cases source with
    | nil =>
      exact ⟨Fin.elim0, List.ofFn_zero.symm, fun i => i.elim0⟩
    | cons head tail =>
      cases hh : checkTerm S scope head <;> cases ht : checkArgs S scope tail <;>
        simp [checkArgs, hh, ht] at h
      cases h
      obtain ⟨values, heval, hdenote⟩ := check_args c agree tail ht
      refine ⟨Fin.cases (head.eval interpret valuation) values, ?_, ?_⟩
      · simp [Arguments.length, Term.evalArgs, List.ofFn_succ, heval]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using check_term c agree head hh
        · simpa using hdenote j
end

theorem check_formula (c : Correspondence M interpret)
    (agree : ∀ i, env i = c.embed (valuation scope.names[i])) (source : Formula)
    {target : ScopedFormula S scope.names.length} (h : checkFormula S scope source = some target) :
    target.holds M env ↔ source.holds interpret valuation := by
  induction source generalizing target with
  | pequal x y =>
    cases hx : checkTerm S scope x <;> cases hy : checkTerm S scope y <;>
      simp [checkFormula, hx, hy] at h
    subst target
    simp only [ScopedFormula.holds, Formula.holds, check_term c agree x hx, check_term c agree y hy]
    exact c.injective.eq_iff
  | pnot p ih =>
    cases hp : checkFormula S scope p <;> simp [checkFormula, hp] at h
    subst target
    exact not_congr (ih hp)
  | por p q ihp ihq =>
    cases hp : checkFormula S scope p <;> cases hq : checkFormula S scope q <;>
      simp [checkFormula, hp, hq] at h
    subst target
    exact or_congr (ihp hp) (ihq hq)

theorem check_eval (c : Correspondence M interpret) {source : Formula}
    {target : ScopedFormula S scope.names.length} (h : checkFormula S scope source = some target) :
    target.translate.eval M (fun i => c.embed (valuation scope.names[i])) ≠ M.primitives.nil ↔
      source.holds interpret valuation :=
  (formula_eval M _ target).trans (check_formula c (fun _ => rfl) source h)

theorem check_valid (c : Correspondence M interpret) (onto : Function.Surjective c.embed)
    {source : Formula} {target : ScopedFormula S scope.names.length}
    (h : checkFormula S scope source = some target) :
    target.sentence.Holds M ↔ source.Valid interpret := by
  refine ⟨fun holds valuation => (check_eval (valuation := valuation) c h).mp (holds _), ?_⟩
  intro valid env
  classical
  let valuation : Valuation := fun name =>
    ((scope.names.finIdxOf? name).map fun i => Classical.choose (onto (env i))).getD Object.nil
  have agree (i : Fin scope.names.length) : env i = c.embed (valuation scope.names[i]) := by
    have hi : scope.names.finIdxOf? scope.names[i] = some i :=
      List.finIdxOf?_eq_some_iff.mpr ⟨rfl, fun j hj he =>
        (Nat.ne_of_lt hj) (scope.distinct.eq_of_getElem_eq (Nat.lt_trans hj i.isLt) i.isLt he)⟩
    change env i =
      c.embed (((scope.names.finIdxOf? scope.names[i]).map fun j =>
        Classical.choose (onto (env j))).getD Object.nil)
    rw [hi]
    exact (Classical.choose_spec (onto (env i))).symm
  exact (formula_eval M env target).mpr ((check_formula c agree source h).mpr (valid valuation))

theorem context_valid (c : Correspondence M interpret) {ctx : Context}
    (premises : ∀ source ∈ ctx.axioms ++ ctx.theorems,
      ∃ target, checkFormula S scope source = some target ∧ target.sentence.Holds M) :
    ctx.Valid interpret := by
  have valid (f : Formula) (hf : f ∈ ctx.axioms ++ ctx.theorems) : f.Valid interpret := by
    obtain ⟨target, checked, holds⟩ := premises f hf
    exact fun valuation => (check_eval (valuation := valuation) c checked).mp (holds _)
  exact ⟨fun f hf => valid f (List.mem_append_left _ hf),
    fun f hf => valid f (List.mem_append_right _ hf)⟩

theorem leaf_derives {P : ACL2.Presentation} {ctx : Context} {method : Method}
    {source : Formula} {target : ScopedFormula P.signature scope.names.length}
    {Γ : Set (ACL2.Sentence P.signature)}
    (rule : method = .axiom ∨ method = .theorem)
    (accepted : (Appeal.node method source [] none).check ctx = true)
    (translated : checkFormula P.signature scope source = some target)
    (premises : ∀ f ∈ ctx.axioms ++ ctx.theorems, ∀ q,
      checkFormula P.signature scope f = some q → q.sentence ∈ Γ) :
    P.Derives Γ target.sentence := by
  rcases rule with rfl | rfl <;>
    simp only [Appeal.check, List.map_nil, checkStep, Bool.and_eq_true, decide_eq_true_eq] at accepted
  · exact .hyp (Or.inr (premises _ (List.mem_append_left _ accepted.1.2) _ translated))
  · exact .hyp (Or.inr (premises _ (List.mem_append_right _ accepted.1.2) _ translated))

theorem reflexivity {P : ACL2.Presentation} {source : Term}
    {target : ScopedFormula P.signature scope.names.length}
    {Γ : Set (ACL2.Sentence P.signature)}
    (h : checkFormula P.signature scope (.pequal source source) = some target) :
    P.Derives Γ target.sentence := by
  cases ht : checkTerm P.signature scope source <;> simp [checkFormula, ht] at h
  subst target
  exact .refl _

end Silmaril.Milawa.ACL2Bridge.Proofs
