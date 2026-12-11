module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Proofs
open Core Elaboration Literals Equations Enumeration
variable {w : World} (h : Carriers w.types) (L : LogicLib w) (k : Codec w)

theorem one_spec (Q : Full w) (f : One L k Q) (δ : TyEnv 1) (z : Bool) (x : (δ 0).carrier) :
    h.elts δ Var (w.runtime _ f.sym δ z x) = {x} := by
  let _ := w.types
  rw [f.agrees]
  ext y
  change h.pred δ Var _ y = true ↔ _
  simp only [one, Term.value, Term.eval]
  erw [k.write_eq, Equiv.apply_symm_apply, Sugar.eval_setLiteral]
  constructor
  · rintro ⟨t, ht, eq⟩; rw [List.mem_singleton.mp ht] at eq; exact eq.symm
  · intro eq; exact ⟨.var 0, List.mem_singleton.mpr rfl, eq.symm⟩

theorem negative_spec (u : Symbol w .member) (f : Negative L u) (δ : TyEnv 1) (z : Bool)
    (x : (δ 0).carrier) (s : @Val 1 w.types δ Pred) :
    w.runtime _ f.sym δ z x s = true ↔ ¬ w.runtime _ u.sym δ z x s = true := by
  let _ := w.types
  rw [f.agrees]
  simp only [negative, Term.value, Term.eval]
  erw [Sugar.eval_neg]
  simp only [Term.eval, inst]
  erw [eq_of_heq ((Ref.mk _ u.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ _)]
  rfl

theorem closed_iff (x : Closed w .bool) :
    (formula x).holds (Development.runtime w) ↔ value x = true := by
  let _ := w.types
  refine ⟨fun e => e Fin.elim0 (Recursion.emptyEnv Fin.elim0), fun e δ ρ => ?_⟩
  change TyEnv 0 at δ
  change Env δ Fin.elim0 at ρ
  cases Subsingleton.elim δ (Fin.elim0 : TyEnv 0)
  cases Subsingleton.elim ρ (Recursion.emptyEnv Fin.elim0)
  exact e

theorem bind_eq {n d : Nat} (δ : TyEnv n) {Γ : Ctx n d} {a u : Ty n}
    (no : Term w.frag Γ a) (body : Term w.frag (Γ.push u) a)
    (ρ : @Env n _ w.types δ Γ) :
    letI := w.types
    (bindValue L no body).eval w.runtime δ ρ = (Term.lam body).eval w.runtime δ ρ := by
  let _ := w.types
  funext x
  simp only [bindValue, Term.eval]
  erw [Sugar.eval_branch]; rfl

section
variable (Q : Full w) (δ : TyEnv 1) (z : Bool) (P : (δ 0).carrier → Bool) (s : @Val 1 w.types δ Pred)

private def env : @Env _ _ w.types δ scope :=
  letI := w.types
  (((Recursion.emptyEnv δ).push (a := .bool) z).push (a := predTy) P).push (a := Pred) s

private theorem domain_mem (x : (δ 0).carrier) :
    letI := w.types
    (domain k Q).mem (a := Var) δ (env δ z P s) x ↔ x ∈ h.elts δ Var s := by
  let _ := w.types
  simp only [domain, Sugar.Domain.mem, Term.eval]
  erw [k.read_eq]; rfl

theorem quantified_spec (all : Bool) (f : Quantified L k Q all) :
    w.runtime _ f.sym δ z P s = true ↔ Quantifies all P (h.elts δ Var s) := by
  let _ := w.types
  rw [f.agrees]
  cases all <;> simp only [quantified, Bool.false_eq_true, ↓reduceIte, Term.value, Term.eval, Quantifies]
  · erw [Sugar.eval_someWhere]
    erw [bind_eq]
    exact exists_congr fun x => and_congr (domain_mem h k Q δ z P s x) Iff.rfl
  · erw [Sugar.eval_every]
    erw [bind_eq]
    exact forall_congr' fun x => imp_congr (domain_mem h k Q δ z P s x) Iff.rfl

theorem filter_spec (f : Filter L k Q) :
    h.elts δ Var (w.runtime _ f.sym δ z P s) = {x ∈ h.elts δ Var s | P x = true} := by
  let _ := w.types
  rw [f.agrees]
  ext y
  change h.pred δ Var _ y = true ↔ _
  simp only [filtering, Term.value, Term.eval]
  erw [k.write_eq, Equiv.apply_symm_apply, Sugar.eval_union]
  erw [bind_eq]
  simp only [Sugar.eval_branch, Term.eval]
  change (∃ x, (domain k Q).mem (a := Var) δ (env δ z P s) x ∧
    (if P x then (L.setLiteral (.full Q) [.var 0]).eval w.runtime δ ((env δ z P s).push (a := Var) x)
      else (L.setLiteral (.full Q) []).eval w.runtime δ ((env δ z P s).push (a := Var) x)) y = true) ↔ _
  constructor
  · rintro ⟨x, hx, hit⟩
    split at hit
    · erw [Sugar.eval_setLiteral] at hit
      obtain ⟨_, ht, e⟩ := hit
      rw [List.mem_singleton.mp ht] at e
      change x = y at e
      subst y
      exact ⟨(domain_mem h k Q δ z P s x).mp hx, by assumption⟩
    · erw [Sugar.eval_setLiteral] at hit
      obtain ⟨_, ht, _⟩ := hit
      cases ht
  · rintro ⟨hy, yes⟩
    refine ⟨y, (domain_mem h k Q δ z P s y).mpr hy, ?_⟩
    erw [ite_eq_left yes, Sugar.eval_setLiteral]
    exact ⟨.var 0, List.mem_singleton.mpr rfl, rfl⟩

end

variable {A : TypeModel} (g : Carriers A) (z : Closed w .bool)
  {x y : SetTerm w} {xs ys : List Nat} (X : Contents h x xs) (Y : Contents h y ys)

include X in
theorem tested (m : Symbol w .member) (job : Realized .member (Schemas.member g) w.frame) (n : Closed w .nat) :
    value (test m .nat z n x) = true ↔ (value n : Nat) ∈ xs := by
  have e : w.types = A := job.choose
  subst A
  change w.runtime _ m.sym nums (value z) (value n) (value x) = true ↔ _
  erw [Schemas.Proofs.law m job]
  change value n ∈ h.elts nums Var (value x) ↔ _
  erw [X]; rfl

include X Y

theorem equal : value x = value y ↔ xs ⊆ ys ∧ ys ⊆ xs := by
  erw [← (h.pred nums Var).injective.eq_iff, Sets.equal_iff]
  change h.elts nums Var (value x) = h.elts nums Var (value y) ↔ _
  erw [X, Y, le_antisymm_iff]
  rfl

theorem smaller (u : Symbol w .proper) (job : Realized .proper g.proper w.frame) :
    value (proper u z x y) = true ↔ xs ⊆ ys ∧ ¬ ys ⊆ xs := by
  have e : w.types = A := job.choose
  subst A
  change w.runtime _ u.sym nums (value z) (value x) (value y) = true ↔ _
  erw [Schemas.Proofs.law u job]
  change h.proper nums (value x) (value y) = true ↔ _
  erw [h.proper_iff, X, Y, lt_iff_le_not_ge]; rfl

theorem combined (o : Binary) (u : Symbol w o.op) (job : Realized o.op (o.value g) w.frame) :
    Contents h (combine o u z x y) (combineLists o xs ys) := by
  have e : w.types = A := job.choose
  subst A
  cases o
  all_goals
    change h.elts nums Var (w.runtime _ u.sym nums (value z) (value x) (value y)) = _
    erw [Schemas.Proofs.law u job]
  · change h.elts nums Var (Binary.union.value h nums (value x) (value y)) = _
    erw [h.union_eq .hol none, X, Y]
    exact Set.ext (fun n => (List.mem_append (a := n)).symm)
  · change h.elts nums Var (Binary.inter.value h nums (value x) (value y)) = _
    erw [h.inter_eq .hol none, X, Y]
    apply Set.ext; intro n
    change Nat at n
    change n ∈ xs ∧ n ∈ ys ↔ n ∈ combineLists .inter xs ys
    simp [combineLists]
  · change h.elts nums Var (Binary.diff.value h nums (value x) (value y)) = _
    erw [h.diff_eq .hol none, X, Y]
    apply Set.ext; intro n
    change Nat at n
    change n ∈ xs ∧ n ∉ ys ↔ n ∈ combineLists .diff xs ys
    simp [combineLists]

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Proofs
