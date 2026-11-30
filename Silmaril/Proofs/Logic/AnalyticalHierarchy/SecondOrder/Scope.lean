module

public import Silmaril.Logic.AnalyticalHierarchy.SecondOrder.Defs

public section

namespace Silmaril.Proofs.Logic.AnalyticalHierarchy.SecondOrder

open Silmaril.Logic.AnalyticalHierarchy
open Silmaril.Logic.AnalyticalHierarchy.SecondOrder
open Silmaril.Logic.Arithmetic.Hierarchy (Quantifier)
open Silmaril.Logic.ArithmeticToSecondOrder (disjunction falsum term term_names)
open Silmaril.Logic.SecondOrderArithmetic (Formula Term)

variable {n s k level : ℕ} {q : Quantifier}

private theorem term_free (t : Silmaril.Logic.Arithmetic.Term n) (ns : Names n)
    {name : ℕ ⊕ ℕ} (h : name ∈ (term (fun i => .var (ns.name i)) t).names.image Sum.inl)
    (ss : Names s) : IsParameter ns ss name := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨i, hi⟩ := term_names t (fun i => .var (ns.name i)) x hx
  exact ⟨i, (Finset.mem_singleton.mp hi).symm⟩

private theorem free_push (ns : Names n) (ss : Names s) {name : ℕ ⊕ ℕ}
    (hne : name ≠ .inl ns.next) (h : IsParameter ns.push ss name) :
    IsParameter ns ss name := by
  cases name with
  | inr X => exact h
  | inl x =>
    obtain ⟨i, hi⟩ := h
    refine Fin.cases (motive := fun i => ns.push.name i = x → IsParameter ns ss (.inl x))
      (fun hx => (hne (congrArg Sum.inl hx.symm)).elim) (fun j hj => ⟨j, hj⟩) i hi

private theorem free_snoc (ns : Names n) (ss : Names s) {name : ℕ ⊕ ℕ}
    (hne : name ≠ .inr ss.next) (h : IsParameter ns ss.snoc name) :
    IsParameter ns ss name := by
  cases name with
  | inl x => exact h
  | inr X =>
    obtain ⟨i, hi⟩ := h
    refine Fin.addCases
      (motive := fun i => ss.snoc.name i = X → IsParameter ns ss (.inr X))
      (fun j hj => ⟨j, by simpa only [Names.snoc, Fin.addCases_left] using hj⟩)
      (fun j hj => ?_) i hi
    have hX : ss.next = X := by simpa only [Names.snoc, Fin.addCases_right] using hj
    exact (hne (congrArg Sum.inr hX.symm)).elim

theorem matrix_free (p : Matrix n s) (ns : Names n) (ss : Names s)
    {name : ℕ ⊕ ℕ} (h : name ∈ (matrix ns ss p).free) :
    IsParameter ns ss name := by
  induction p with
  | bot => simp [matrix, falsum, Formula.free, Term.names] at h
  | equal u v =>
    simp only [matrix, Formula.free, Finset.image_union, Finset.mem_union] at h
    exact h.elim (fun hu => term_free u ns hu ss) (fun hv => term_free v ns hv ss)
  | member u i =>
    simp only [matrix, Formula.free, Finset.mem_union, Finset.mem_singleton] at h
    exact h.elim (fun hu => term_free u ns hu ss) (fun hname => hname.symm ▸ ⟨i, rfl⟩)
  | imp p r hp hr | conj p r hp hr | disj p r hp hr =>
    simp only [matrix, disjunction, Formula.free, Finset.mem_union] at h
    exact h.elim (hp ns ss) (hr ns ss)
  | all p hp | ex p hp =>
    simp only [matrix, Formula.free, Finset.mem_erase] at h
    exact free_push ns ss h.1 (hp ns.push ss h.2)

private theorem bindBlock_free (q : Quantifier) (ns : Names n) (ss : Names s)
    (body : Names (s + k) → Formula ℕ)
    (h : ∀ inner name, name ∈ (body inner).free → IsParameter ns inner name)
    {name : ℕ ⊕ ℕ} (hname : name ∈ (bindBlock q k ss body).free) :
    IsParameter ns ss name := by
  induction k with
  | zero => exact h ss name hname
  | succ k ih =>
    apply ih _ _ hname
    intro inner name hinner
    have hbound : name ≠ .inr inner.next ∧ name ∈ (body inner.snoc).free := by
      cases q <;> simpa only [bindSet, Formula.free, Finset.mem_erase] using hinner
    exact free_snoc ns inner hbound.1 (h inner.snoc name hbound.2)

theorem prenex_free (p : Prenex q level n s) (ns : Names n) (ss : Names s)
    {name : ℕ ⊕ ℕ} (h : name ∈ (prenex ns ss p).free) :
    IsParameter ns ss name := by
  induction p generalizing name with
  | matrix p => exact matrix_free p ns ss h
  | @block q level n s width p ih =>
    exact bindBlock_free q ns ss _ (fun inner _ hinner => ih ns inner hinner) h

theorem closed_of_parameters (φ : Formula ℕ)
    (h : ∀ name ∈ φ.free, IsParameter (n := 0) (s := 0)
      (Names.ofSlots Fin.elim0) (Names.ofSlots Fin.elim0) name) :
    φ.Closed := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro name hname
  have hparam := h name hname
  cases name <;> exact hparam.elim (fun i _ => Fin.elim0 i)

end Silmaril.Proofs.Logic.AnalyticalHierarchy.SecondOrder
