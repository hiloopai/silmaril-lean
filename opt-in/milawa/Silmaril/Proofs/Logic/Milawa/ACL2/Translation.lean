module

public import Silmaril.Logic.Milawa.ACL2.Defs

public section

namespace Silmaril.Milawa.ACL2Bridge.Proofs

open CategoryTheory Silmaril.Logic
open ACL2 (Signature Model Presentation)

variable {S T U : Signature} {n : Nat}

theorem quote_map (σ : S ⟶ T) (q : Quotation) :
    (q.translate : ACL2.Term S n).map σ = q.translate := by
  induction q <;> simp_all [Quotation.translate, ACL2.Term.map]

theorem term_map (σ : S ⟶ T) (t : ScopedTerm S n) :
    (t.map σ).translate = t.translate.map σ := by
  induction t with
  | var => rfl
  | quote q => exact (quote_map σ q).symm
  | call name allowed arity args ih =>
    simp only [ScopedTerm.map, ScopedTerm.translate, ACL2.Term.map, Signature.Hom.symbol]
    exact congrArg (ACL2.Term.app _) (funext ih)

theorem formula_map (σ : S ⟶ T) (p : ScopedFormula S n) :
    (p.map σ).translate = p.translate.map σ := by
  induction p <;> simp_all [ScopedFormula.map, ScopedFormula.translate, term_map, ACL2.Term.map]

theorem term_map_id (t : ScopedTerm S n) : t.map (𝟙 S) = t := by
  induction t with
  | var | quote => rfl
  | call name allowed arity args ih =>
    exact congrArg (ScopedTerm.call name allowed arity) (funext ih)

theorem term_map_comp (σ : S ⟶ T) (τ : T ⟶ U) (t : ScopedTerm S n) :
    t.map (σ ≫ τ) = (t.map σ).map τ := by
  induction t with
  | var | quote => rfl
  | call name allowed arity args ih =>
    exact congrArg (ScopedTerm.call name allowed _) (funext ih)

theorem formula_map_id (p : ScopedFormula S n) : p.map (𝟙 S) = p := by
  induction p <;> simp_all [ScopedFormula.map, term_map_id]

theorem formula_map_comp (σ : S ⟶ T) (τ : T ⟶ U) (p : ScopedFormula S n) :
    p.map (σ ≫ τ) = (p.map σ).map τ := by
  induction p <;> simp_all [ScopedFormula.map, term_map_comp]

theorem quote_eval (M : Model S) (env : Fin n → M.primitives.Value) (q : Quotation) :
    q.translate.eval M env = q.denote M.primitives := by
  induction q <;> simp_all [Quotation.translate, Quotation.denote, ACL2.Term.eval]

theorem term_eval (M : Model S) (env : Fin n → M.primitives.Value) (t : ScopedTerm S n) :
    t.translate.eval M env = t.denote M env := by
  induction t with
  | var => rfl
  | quote q => exact quote_eval M env q
  | call name allowed arity args ih =>
    exact congrArg (M.interpret ⟨callName name, arity⟩) (funext ih)

theorem formula_eval (M : Model S) (env : Fin n → M.primitives.Value) (p : ScopedFormula S n) :
    p.translate.eval M env ≠ M.primitives.nil ↔ p.holds M env := by
  classical
  induction p with
  | equal x y =>
    simp [ScopedFormula.translate, ScopedFormula.holds, ACL2.Term.eval, term_eval,
      ACL2.Primitives.equal, ACL2.Primitives.ofBool, M.primitives.truth_ne_nil]
  | not p ih =>
    by_cases h : p.translate.eval M env = M.primitives.nil
    · exact iff_of_true (by simp [ScopedFormula.translate, ACL2.Term.eval, ACL2.Primitives.ite,
        h, M.primitives.truth_ne_nil]) (fun hp => ih.mpr hp h)
    · exact iff_of_false (by simp [ScopedFormula.translate, ACL2.Term.eval, ACL2.Primitives.ite, h])
        (not_not.mpr (ih.mp h))
  | or p q ihp ihq =>
    by_cases h : p.translate.eval M env = M.primitives.nil
    · have hn : ¬p.holds M env := fun hp => ihp.mpr hp h
      simp [ScopedFormula.translate, ScopedFormula.holds, ACL2.Term.eval, ACL2.Primitives.ite,
        h, hn, ihq]
    · simp [ScopedFormula.translate, ScopedFormula.holds, ACL2.Term.eval, ACL2.Primitives.ite,
        h, ihp.mp h, M.primitives.truth_ne_nil]

theorem formula_boolean (M : Model S) (env : Fin n → M.primitives.Value)
    (p : ScopedFormula S n) :
    p.translate.eval M env = M.primitives.truth ∨
      p.translate.eval M env = M.primitives.nil := by
  induction p with
  | equal =>
    simp only [ScopedFormula.translate, ACL2.Term.eval, ACL2.Primitives.equal,
      ACL2.Primitives.ofBool]
    split <;> simp
  | not =>
    simp only [ScopedFormula.translate, ACL2.Term.eval, ACL2.Primitives.ite]
    split <;> simp
  | or p q _ ihq =>
    simp only [ScopedFormula.translate, ACL2.Term.eval, ACL2.Primitives.ite]
    split
    · exact ihq
    · exact Or.inl rfl

theorem formula_holds_map (σ : S ⟶ T) (M : Model T) (env : Fin n → M.primitives.Value)
    (p : ScopedFormula S n) :
    (p.map σ).holds M env ↔ p.holds (M.reduct σ) env := by
  rw [← formula_eval M env (p.map σ), ← formula_eval (M.reduct σ) env p,
    formula_map, ACL2.Term.eval_map]
  rfl

section Recheck

variable {scope : Scope}

mutual
  theorem check_term_map (σ : S ⟶ T) (source : Term)
      {target : ScopedTerm S scope.names.length} (h : checkTerm S scope source = some target) :
      checkTerm T scope source = some (target.map σ) := by
    cases source with
    | var name =>
      cases hi : scope.names.finIdxOf? name with
      | none => simp [checkTerm, hi] at h
      | some i =>
        by_cases hn : variableName name = true <;> simp [checkTerm, hi, hn] at h ⊢
        subst target
        rfl
    | quote x =>
      cases hq : Quotation.read x <;> simp [checkTerm, hq] at h ⊢
      subst target
      rfl
    | call name args =>
      by_cases ha : allowedCall name = true <;> simp [checkTerm, ha] at h
      by_cases hn : S.arity (callName name) = some args.length <;> simp [hn] at h
      cases hs : checkArgs S scope args <;> simp [hs] at h
      subst target
      simp [checkTerm, ha, σ.preserve hn, check_args_map σ args hs, ScopedTerm.map]

  theorem check_args_map (σ : S ⟶ T) (source : Arguments)
      {target : Fin source.length → ScopedTerm S scope.names.length}
      (h : checkArgs S scope source = some target) :
      checkArgs T scope source = some (fun i => (target i).map σ) := by
    cases source with
    | nil =>
      simp only [checkArgs] at h ⊢
      exact congrArg some (funext fun i => i.elim0)
    | cons head tail =>
      cases hh : checkTerm S scope head <;> cases ht : checkArgs S scope tail <;>
        simp [checkArgs, hh, ht] at h
      cases h
      simp only [checkArgs, check_term_map σ head hh, check_args_map σ tail ht]
      exact congrArg some (funext fun i => Fin.cases rfl (fun _ => rfl) i)
end

theorem check_formula_map (σ : S ⟶ T) (source : Formula)
    {target : ScopedFormula S scope.names.length} (h : checkFormula S scope source = some target) :
    checkFormula T scope source = some (target.map σ) := by
  induction source generalizing target with
  | pequal x y =>
    cases hx : checkTerm S scope x <;> cases hy : checkTerm S scope y <;>
      simp [checkFormula, hx, hy] at h
    subst target
    simp [checkFormula, check_term_map σ x hx, check_term_map σ y hy, ScopedFormula.map]
  | pnot p ih =>
    cases hp : checkFormula S scope p <;> simp [checkFormula, hp] at h
    subst target
    simp [checkFormula, ih hp, ScopedFormula.map]
  | por p q ihp ihq =>
    cases hp : checkFormula S scope p <;> cases hq : checkFormula S scope q <;>
      simp [checkFormula, hp, hq] at h
    subst target
    simp [checkFormula, ihp hp, ihq hq, ScopedFormula.map]

end Recheck

end Silmaril.Milawa.ACL2Bridge.Proofs
