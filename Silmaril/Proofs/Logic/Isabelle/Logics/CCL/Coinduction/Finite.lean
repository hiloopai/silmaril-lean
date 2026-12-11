module

public import Silmaril.Logic.Isabelle.Logics.CCL.Coinduction.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Coinduction

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.CCL Computational

variable {k m : ℕ} {Γ : List (FOL.Formula k)}

theorem sub_quote (t : Term) (σ : Fin k → FOL.Term m) : (quote t).subst σ = quote t := by
  induction t <;> simp only [quote, call, sub_con, sub_binary, *]

theorem sub_quoteSet (a : SetExp) (σ : Fin k → FOL.Term m) : (quoteSet a).subst σ = quoteSet a := by
  induction a <;> simp only [quoteSet, mapSet, sub_con, sub_unary, sub_binary, *]

private theorem shift_member (t : Term) (a : SetExp) : (member t a).shift = mem (quote t) (quoteSet a) := by
  simp only [member, mem, FOL.Formula.shift, sub_rel, sub_quote, sub_quoteSet]

theorem finite_mem {t : Term} {xs : List Term} (h : t ∈ xs) :
    Deduces ObjectLaw [] (member t (.finite xs)) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    apply Deduces.mp (Deduces.right (Law.cup t (.singleton x) (.finite xs)).object)
    rcases List.mem_cons.mp h with rfl | k
    · exact Deduces.disjI1 (Deduces.mp (Deduces.right (Law.singleton _ _).object) (Deduces.refl _))
    · exact Deduces.disjI2 (ih k)

private theorem finite_elim (x a : FOL.Term k) (xs : List Term)
    (each : ∀ t ∈ xs, Deduces ObjectLaw Γ (mem (quote t) a))
    (h : Deduces ObjectLaw Γ (mem x (quoteSet (.finite xs)))) : Deduces ObjectLaw Γ (mem x a) := by
  induction xs generalizing Γ with
  | nil => exact Deduces.falseE (Deduces.mp (Collection.empty x).object h)
  | cons t ts ih =>
    let l := mem x (quoteSet (.singleton t))
    let r := mem x (quoteSet (.finite ts))
    have cases' : Deduces ObjectLaw Γ (.disj l r) :=
      Deduces.mp (Deduces.left (Collection.cup x _ _).object) h
    apply Deduces.disjE cases'
    · have e : Deduces ObjectLaw (l :: Γ) (.eq (project x) (quote t)) :=
        Deduces.mp (Deduces.left (Collection.singleton x t).object) (Deduces.hyp (by simp [l]))
      have memt := Deduces.weaken (Δ := l :: Γ) (by simp) (each t (by simp))
      exact Deduces.mp (Deduces.right (Collection.project x a).object)
        (Deduces.rel_left Symbol.mem a e.symm memt)
    · exact ih (fun u hu => Deduces.weaken (by simp) (each u (List.mem_cons_of_mem _ hu)))
        (Deduces.hyp (by simp [r]))

private theorem discharge {p : FOL.Formula k} (ds : ∀ q ∈ Γ, Deduces ObjectLaw [] q)
    (d : Deduces ObjectLaw Γ p) : Deduces ObjectLaw [] p := by
  induction Γ with
  | nil => exact d
  | cons q Γ ih =>
    exact ih (fun r hr => ds r (List.mem_cons_of_mem _ hr))
      (Deduces.mp (Deduces.impI d) (Deduces.weaken (by simp) (ds q (by simp))))

/-- Introduce a fresh variable, use finite set elimination and discharge the
closed hypotheses only after generalizing. -/
theorem finite_subset (xs : List Term) (a : SetExp)
    (h : ∀ t ∈ xs, Deduces ObjectLaw [] (member t a)) :
    Deduces ObjectLaw [] (included (.finite xs) a) := by
  let Γ := xs.map fun t => member t a
  apply discharge (Γ := Γ)
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact h t ht
  unfold included subset
  apply Deduces.allI
  simp only [shift_eq_sub, sub_quoteSet]
  apply Deduces.impI
  apply finite_elim (.var 0) (quoteSet a) xs
  · intro t ht
    apply Deduces.hyp
    rw [← shift_member]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨member t a, List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩)
  · exact Deduces.hyp (by simp)

variable {q : Bool} {rows : List Term} {s t row : Term}

private theorem from_evals {v w : Value} {a : SetExp}
    (l : Eval s v) (r : Eval t w) (h : Deduces ObjectLaw [] (member (.pair v.term w.term) a)) :
    Deduces ObjectLaw [] (member (.pair s t) a) := by
  have eq := Deduces.binary_cong (Symbol.body (.pair .x .y) .tt) l.object_eq r.object_eq
  exact Deduces.rel_left Symbol.mem (quoteSet a) eq.symm h

private theorem in_generator (h : Progress q rows row) :
    Deduces ObjectLaw [] (member row (.map (.gen q) (.finite rows))) := by
  cases h with
  | bot k =>
    cases q with
    | false => exact (Law.po_bot _ _).object
    | true => rw [k rfl]; exact (Law.eq_bot _).object
  | bit l r => exact from_evals l r (Law.gen_bit _ _ _).object
  | pair l r x y =>
    exact from_evals l r
      (Deduces.mp (Deduces.mp (Law.gen_pair _ _ _ _ _ _).object (finite_mem x)) (finite_mem y))

theorem coinduct_rows (step : ∀ x ∈ rows, Progress q rows x) (start : row ∈ rows) :
    Deduces ObjectLaw [] (member row (.gfp (.gen q))) :=
  Deduces.mp (Deduces.mp (Law.coinduct row (.gen q) (.finite rows)).object (finite_mem start))
    (finite_subset rows _ fun x hx => in_generator (step x hx))

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Coinduction
