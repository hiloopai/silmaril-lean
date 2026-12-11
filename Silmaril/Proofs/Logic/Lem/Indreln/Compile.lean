module

public import Silmaril.Logic.Lem.Indreln.Compile.Defs
public import Silmaril.Logic.Lem.Indreln.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Binders

public section

namespace Silmaril.Logic.Lem.Indreln.Proofs

open Core Binders

variable {T : TypeModel} {n m d k : Nat} {F : Fragment} {σ : Signature n m} {Γ : Ctx n d} {Δ : Ctx n k}
  (M : Model F) (δ : TyEnv n)

theorem relations_characteristic (X : Relations T σ δ) : relations (characteristic X) = X := by
  classical
  funext i
  ext xs
  change Curried.uncurry δ _ .bool (Curried.curry δ _ .bool _) xs = true ↔ xs ∈ X i
  erw [Curried.uncurry_curry, decide_eq_true_eq]

private theorem eval_all (a : Ty n) (t : Compile.Formula F (Γ.push a)) (ρ : Env δ Γ) :
    (Compile.all a t).eval (Compile.model M) δ ρ = true ↔
      ∀ x, t.eval (Compile.model M) δ (ρ.push x) = true := by
  classical
  change decide (∀ x, t.eval (Compile.model M) δ (ρ.push x) = true) = true ↔ _
  exact decide_eq_true_iff

theorem eval_alls (t : Compile.Formula F (under Γ Δ)) (ρ : Env δ Γ) :
    (Compile.alls Δ t).eval (Compile.model M) δ ρ = true ↔
      ∀ xs, t.eval (Compile.model M) δ (extend ρ xs) = true := by
  induction k generalizing d with
  | zero => exact ⟨fun h _ => h, fun h => h fun i => i.elim0⟩
  | succ k ih =>
      rw [Compile.alls, eval_all]
      constructor
      · intro h xs
        exact (ih t (ρ.push (xs 0))).mp (h _) (Fin.tail xs)
      · intro h x
        exact (ih t (ρ.push x)).mpr fun xs => h (Fin.cons x xs)

theorem eval_and (p q : Compile.Formula F Γ) (ρ : Env δ Γ) :
    (Compile.cond p q (.bool false)).eval (Compile.model M) δ ρ = true ↔
      p.eval (Compile.model M) δ ρ = true ∧ q.eval (Compile.model M) δ ρ = true := by
  have h (a b : Bool) : (if a then b else false) = true ↔ a = true ∧ b = true := by
    cases a <;> simp
  exact h _ _

private theorem eval_or (p q : Compile.Formula F Γ) (ρ : Env δ Γ) :
    (Compile.cond p (.bool true) q).eval (Compile.model M) δ ρ = true ↔
      p.eval (Compile.model M) δ ρ = true ∨ q.eval (Compile.model M) δ ρ = true := by
  have h (a b : Bool) : (if a then true else b) = true ↔ a = true ∨ b = true := by
    cases a <;> simp
  exact h _ _

theorem eval_imp (p q : Compile.Formula F Γ) (ρ : Env δ Γ) :
    (Compile.cond p q (.bool true)).eval (Compile.model M) δ ρ = true ↔
      (p.eval (Compile.model M) δ ρ = true → q.eval (Compile.model M) δ ρ = true) := by
  have h (a b : Bool) : (if a then b else true) = true ↔ (a = true → b = true) := by
    cases a <;> simp
  exact h _ _

private theorem eval_expr {a : Ty n} (v : Ren Γ Δ) (t : Term F Γ a) (ρ : Env δ Δ) :
    (Compile.expr v t).eval (Compile.model M) δ ρ = t.eval M δ (v.pull ρ) :=
  (Term.eval_map Hom.left _ _ _ _).trans (eval_rename M δ t v ρ)

theorem eval_atom (p : Ren (predicateTypes σ) Δ) (v : Ren Γ Δ) (a : Atom F σ Γ)
    (ρ : Env δ Δ) :
    (Compile.atom p v a).eval (Compile.model M) δ ρ = true ↔
      (a.fact M δ (v.pull ρ)).holds (relations (p.pull ρ)) := by
  rw [Compile.atom, Term.eval_apps, eval_var]
  simp only [eval_expr]
  rfl

theorem eval_premise (p : Ren (predicateTypes σ) Δ) (v : Ren Γ Δ)
    (t : Premise F σ Γ) (ρ : Env δ Δ) :
    (Compile.premise p v t).eval (Compile.model M) δ ρ = true ↔
      t.holds M δ (relations (p.pull ρ)) (v.pull ρ) := by
  induction t with
  | test t => simp only [Compile.premise, eval_expr, Premise.holds]
  | call a => exact eval_atom M δ p v a ρ
  | both l r hl hr => exact (eval_and M δ _ _ ρ).trans (and_congr hl hr)
  | either l r hl hr => exact (eval_or M δ _ _ ρ).trans (or_congr hl hr)

theorem eval_clause (p : Ren (predicateTypes σ) Δ) (r : Rule F σ) (ρ : Env δ Δ) :
    (Compile.clause p r).eval (Compile.model M) δ ρ = true ↔
      r.closed M δ (relations (p.pull ρ)) := by
  simp only [Compile.clause, eval_alls, eval_imp, eval_premise, eval_atom,
    pull_comp, pull_inner, pull_outer, Rule.closed]

private theorem eval_clauses (p : Ren (predicateTypes σ) Δ) (rs : List (Rule F σ)) (ρ : Env δ Δ) :
    (Compile.clauses p rs).eval (Compile.model M) δ ρ = true ↔
      ∀ r ∈ rs, r.closed M δ (relations (p.pull ρ)) := by
  induction rs with
  | nil => exact ⟨fun _ _ hr => (List.not_mem_nil hr).elim, fun _ => rfl⟩
  | cons r rs ih => simp only [Compile.clauses, eval_and, eval_clause, ih, List.forall_mem_cons]

theorem eval_intersectionIn
    (test : ∀ {l} {Ξ : Ctx n l}, Ren Γ Ξ → Ren (predicateTypes σ) Ξ → Compile.Formula F Ξ)
    (P : Env δ Γ → Relations T σ δ → Prop)
    (h : ∀ {l} {Ξ : Ctx n l} (r : Ren Γ Ξ) (p : Ren (predicateTypes σ) Ξ) (ρ : Env δ Ξ),
      (test r p).eval (Compile.model M) δ ρ = true ↔ P (r.pull ρ) (relations (p.pull ρ)))
    (η : Env δ Γ) (i : Fin m) (xs : Args T σ δ i) :
    applyPred (σ i).types ((Compile.intersectionIn Γ test i).eval (Compile.model M) δ η) xs = true ↔
      ∀ X, P η X → xs ∈ X i := by
  simp only [Compile.intersectionIn, eval_lams]
  erw [eval_alls]
  simp only [eval_imp, h, Term.eval_apps, eval_var, pull_comp, pull_inner, pull_outer]
  change (∀ ps : Env δ (predicateTypes σ), P η (relations ps) → xs ∈ relations ps i) ↔ _
  constructor
  · intro incl X
    have hx := incl (characteristic X)
    rwa [relations_characteristic] at hx
  · exact fun incl ps => incl (relations ps)

theorem eval_intersection (test : Compile.Test F σ) (P : Relations T σ δ → Prop)
    (h : ∀ {l} {Ξ : Ctx n l} (p : Ren (predicateTypes σ) Ξ) (ρ : Env δ Ξ),
      (test p).eval (Compile.model M) δ ρ = true ↔ P (relations (p.pull ρ)))
    (i : Fin m) (xs : Args T σ δ i) :
    applyPred (σ i).types ((Compile.intersection test i).value (Compile.model M) δ) xs = true ↔
      ∀ X, P X → xs ∈ X i :=
  eval_intersectionIn M δ (Γ := Fin.elim0) (fun _ p => test p) (fun _ => P) (fun _ => h) (fun i => i.elim0) i xs

theorem eval_declaration (B : Block F σ) (i : Fin m) (xs : Args T σ δ i) :
    applyPred (σ i).types ((Compile.declaration B i).value (Compile.model M) δ) xs = true ↔
      xs ∈ B.denotes M δ i := by
  exact (eval_intersection M δ _ (B.Closed M δ) (fun p ρ => eval_clauses M δ p B.rules ρ) i xs).trans
    (B.mem_iff M δ i xs).symm

theorem applyPred_ext {f g : Val δ (predTy Δ)}
    (h : ∀ xs, applyPred Δ f xs = true ↔ applyPred Δ g xs = true) : f = g := by
  induction k with
  | zero => exact Bool.eq_iff_iff.mpr (h (fun i => i.elim0))
  | succ k ih =>
      funext x
      exact ih (Δ := Fin.tail Δ) (fun xs => h (Fin.cons x xs))

theorem value_eq (B : Block F σ) (i : Fin m) :
    (Compile.declaration B i).value (Compile.model M) δ = characteristic (B.denotes M δ) i := by
  refine applyPred_ext δ (Δ := (σ i).types) (fun xs => ?_)
  rw [eval_declaration]
  change xs ∈ B.denotes M δ i ↔ xs ∈ relations (characteristic (B.denotes M δ)) i
  rw [relations_characteristic]

theorem eval_query (B : Block F σ) (a : Atom F σ Γ) (ρ : Env δ Γ) :
    (Compile.query B a).eval (Compile.model M) δ ρ = true ↔
      (a.fact M δ ρ).holds (B.denotes M δ) := by
  rw [Compile.query, Term.eval_apps, eval_rename]
  have he : Ren.pull (Γ := Fin.elim0) (fun i => i.elim0) ρ = fun i => i.elim0 :=
    funext fun i => i.elim0
  rw [he]
  simp only [Term.eval_map]
  exact eval_declaration M δ B a.rel _

theorem eval_invoke (B : Block F σ) (a : Atom F σ Γ) (ρ : Env δ Γ) :
    (Compile.invoke a).eval (Compile.extend B M) δ ρ = true ↔
      (a.fact M δ ρ).holds (B.denotes M δ) := by
  erw [Compile.invoke, Term.eval_apps, eval_global]
  simp only [Term.eval_map]
  exact eval_declaration M δ B a.rel _

end Silmaril.Logic.Lem.Indreln.Proofs
