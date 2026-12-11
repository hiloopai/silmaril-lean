module

public import Silmaril.Logic.Lem.TupleShape.Defs
import Silmaril.Proofs.Logic.Lem.TupleShape.Substitution

public section
namespace Silmaril.Logic.Lem.TupleShape.Proofs
open Core

variable {n m k l : Nat}

theorem notTagged {c : TypeCtor} (ok : c.name ≠ "#tuple") : tagged c = false := by
  simp only [tagged, decide_eq_false_iff_not]
  exact fun h => ok (congrArg TypeCtor.name h.1)

theorem clear_erase {n k} (a : Numeric.Ty n k) (ν μ : Numeric.Assignment k) :
    clear (a.erase ν) = clear (a.erase μ) := by
  induction a with
  | prod x y _ _ => cases y <;> simp_all [clear, Numeric.Ty.erase, Ty.specialize]
  | _ => simp only [clear, Numeric.Ty.erase, Ty.specialize, *]

theorem allowed_erase (b) (a : Numeric.Ty n k) (ν : Numeric.Assignment k) :
    allowed b (a.erase ν) = Symbolic.allowed b a := by
  induction a <;> simp only [allowed, Symbolic.allowed, Numeric.Ty.erase, Ty.specialize, *]

theorem allowed_subst (b) (a : Ty n) (σ : Fin n → Ty m) (good : ∀ i, allowed b (σ i)) :
    allowed b (a.subst σ) = allowed b a := by
  induction a <;> simp only [allowed, Ty.subst, mappedArgs_eq, *]

theorem symbolic_allowed_subst (b) (a : Numeric.Ty n k) (τ : Fin n → Numeric.Ty m l) (σ : Fin k → NumExpr l)
    (good : ∀ i, Symbolic.allowed b (τ i)) : Symbolic.allowed b (a.subst τ σ) = Symbolic.allowed b a := by
  induction a <;> simp only [Symbolic.allowed, Numeric.Ty.subst, *]

theorem allowed_ofCore (b) (a : Ty n) (τ : Fin n → Numeric.Ty m k) (good : ∀ i, Symbolic.allowed b (τ i)) :
    Symbolic.allowed b (Numeric.Ty.ofCore τ a) = allowed b a := by
  induction a <;> simp only [Symbolic.allowed, allowed, Numeric.Ty.ofCore, *]

theorem ordinary (a : Ty n) (h : Ordinary a) : Valid a ∧ lower a = a := by
  induction a with
  | named c ws ts ih =>
    simp [Ordinary, allowed] at h
    have args := fun i => ih i (h.2 i)
    simp [Valid, allowed, lower, rebuild, notTagged h.1, h.1, fun i => (args i).2]
    exact fun i => (args i).1
  | _ => simp_all [Ordinary, Valid, allowed, lower]

theorem symbolic_ordinary (a : Numeric.Ty n k) (h : Symbolic.Ordinary a) : Symbolic.Valid a ∧ Symbolic.lower a = a := by
  induction a with
  | named c ws ts ih =>
    simp [Symbolic.Ordinary, Symbolic.allowed] at h
    have args := fun i => ih i (h.2 i)
    simp [Symbolic.Valid, Symbolic.allowed, Symbolic.lower, rebuild, notTagged h.1, h.1, fun i => (args i).2]
    exact fun i => (args i).1
  | _ => simp_all [Symbolic.Ordinary, Symbolic.Valid, Symbolic.allowed, Symbolic.lower]

private theorem nest_ordinary (x : Ty n) (xs : List (Ty n)) (h : ∀ a ∈ x :: xs, Ordinary a) :
    Ordinary (nest Ty.prod x xs) := by
  induction xs generalizing x with
  | nil => exact h x (by simp)
  | cons y ys ih =>
    obtain ⟨hp, hs⟩ := List.forall_mem_cons.mp h
    exact Bool.and_eq_true_iff.mpr ⟨hp, ih y hs⟩

theorem lower_ordinary (a : Ty n) (h : Valid a) : Ordinary (lower a) := by
  induction a with
  | named c ws ts ih =>
    simp [Valid, allowed] at h
    have args := fun i => ih i (h.2 i)
    simp only [lower, rebuild]
    split
    · rename_i tag
      have enough : 3 ≤ c.arity := (of_decide_eq_true tag).2
      have all : ∀ x ∈ List.ofFn (fun i => lower (ts i)), Ordinary x := by simpa [List.mem_ofFn] using args
      generalize eq : List.ofFn (fun i => lower (ts i)) = xs at all ⊢
      have len : xs.length = c.arity := by rw [← eq, List.length_ofFn]
      rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> try {simp at len; omega}
      exact nest_ordinary x (y :: z :: zs) all
    · rename_i notTag
      simp [Ordinary, allowed, h.1.resolve_right notTag]
      exact args
  | _ => simp_all [Ordinary, Valid, allowed, lower]

theorem symbolic_lower_ordinary (a : Numeric.Ty n k) (h : Symbolic.Valid a) :
    Symbolic.Ordinary (Symbolic.lower a) := by
  let ν : Numeric.Assignment k := fun _ => 0
  have ok := lower_ordinary (a.erase ν) (by simpa only [Valid, allowed_erase] using h)
  simpa only [Ordinary, lower_erase, allowed_erase] using ok

private theorem clear_prod {x y : Ty n} (h : clear (.prod x y)) : clear x ∧ clear y := by
  cases y <;> simp_all [clear]

theorem clear_ordinary (a : Ty n) (h : clear a) : Ordinary a := by
  induction a with
  | prod x y ih₁ ih₂ => exact Bool.and_eq_true_iff.mpr ⟨ih₁ (clear_prod h).1, ih₂ (clear_prod h).2⟩
  | named c ws ts ih =>
    simp [clear] at h
    simp [Ordinary, allowed, h.1]
    exact fun i => ih i (h.2 i)
  | _ => simp_all [Ordinary, allowed, clear]

theorem unique_clear (a : Ty n) (h : clear (lower a)) : lower a = a := by
  induction a with
  | prod x y ih₁ ih₂ =>
    change clear (.prod (lower x) (lower y)) at h
    simp only [lower, ih₁ (clear_prod h).1, ih₂ (clear_prod h).2]
  | named c ws ts ih =>
    by_cases tag : tagged c
    · have enough : 3 ≤ c.arity := (of_decide_eq_true tag).2
      simp only [lower, rebuild, tag, ↓reduceIte] at h
      generalize eq : List.ofFn (fun i => lower (ts i)) = xs at h
      have len : xs.length = c.arity := by rw [← eq, List.length_ofFn]
      rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> try {simp at len; omega}
      cases h
    · simp [lower, rebuild, tag, clear] at h
      simp [lower, rebuild, tag, fun i => ih i (h.2 i)]
  | _ => simp_all [lower, clear]

end Silmaril.Logic.Lem.TupleShape.Proofs
