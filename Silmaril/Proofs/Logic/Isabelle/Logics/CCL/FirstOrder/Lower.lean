module

public import Silmaril.Logic.Isabelle.Logics.CCL.FirstOrder.Laws

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Lower

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.CCL Computational

variable {s t : Term}

theorem obj_eq : obj s = obj t ↔ Equiv s t :=
  ⟨fun h => cls_eq.mp (congrArg Prod.fst h), fun h => Prod.ext (cls_eq.mpr h) rfl⟩

theorem setBox_eq {a b : Set Program} : setBox a = setBox b ↔ a = b :=
  ⟨congrArg Prod.snd, congrArg setBox⟩

theorem repr_obj (t : Term) : Equiv (reprTerm (obj t)) t :=
  cls_eq.mp (Quotient.out_eq _)

theorem repr_below (s t : Term) : Below (reprTerm (obj s)) (reprTerm (obj t)) ↔ Below s t := by
  obtain ⟨h, h'⟩ := eq_iff.mp (repr_obj s)
  obtain ⟨k, k'⟩ := eq_iff.mp (repr_obj t)
  exact ⟨fun m => h'.trans (m.trans k), fun m => h.trans (m.trans k')⟩

theorem body_obj (b : Body) (c x y : Term) :
    obj (b.run c (reprTerm (obj x)) (reprTerm (obj y))) = obj (b.run c x y) := by
  obtain ⟨h, h'⟩ := eq_iff.mp (repr_obj x)
  obtain ⟨k, k'⟩ := eq_iff.mp (repr_obj y)
  exact obj_eq.mpr (eq_iff.mpr ⟨compatible b (.refl _) h k, compatible b (.refl _) h' k'⟩)

variable (M : Model) {k} (η : Fin k → (firstOrder M).carrier)

theorem eval_body (b : Body) (c : Term) (x y : FOL.Term k) :
    FOL.eval (firstOrder M) η (binary (Symbol.body b c) x y) =
      obj (b.run c (reprTerm (FOL.eval (firstOrder M) η x)) (reprTerm (FOL.eval (firstOrder M) η y))) :=
  eval_binary (algebra M) η _ _ _

theorem eval_quote (t : Term) : FOL.eval (firstOrder M) η (quote t) = obj t := by
  induction t with
  | bit b => exact eval_con (algebra M) η _
  | pair x y h j => simp only [quote, eval_body, h, j, body_obj]; rfl
  | app x y h j => simp only [quote, eval_body, h, j, body_obj]; rfl
  | lam b c h => simp only [quote, call, eval_body, h, body_obj]; rfl
  | cases t d e p l c h _ _ j =>
    refine (eval_binary (algebra M) η _ _ _).trans ?_
    change obj (.cases (reprTerm (FOL.eval (firstOrder M) η (quote t))) d e p l
      (reprTerm (FOL.eval (firstOrder M) η (quote c)))) = _
    rw [h, j]
    obtain ⟨h, h'⟩ := eq_iff.mp (repr_obj t)
    obtain ⟨k, k'⟩ := eq_iff.mp (repr_obj c)
    exact obj_eq.mpr (eq_iff.mpr ⟨cases_compatible d e p l h k, cases_compatible d e p l h' k'⟩)

theorem eval_map (f : MapExp) (a : FOL.Term k) :
    FOL.eval (firstOrder M) η (mapSet f a) = setBox (f.denote M (FOL.eval (firstOrder M) η a).2) :=
  eval_unary (algebra M) η _ _

theorem eval_set (a : SetExp) : FOL.eval (firstOrder M) η (quoteSet a) = setBox (a.denote M) := by
  induction a with
  | cup a b h j | cap a b h j =>
    refine (eval_binary (algebra M) η _ _ _).trans ?_
    erw [h, j]; rfl
  | map f a h => simp only [quoteSet, eval_map, h]; rfl
  | collect | empty | singleton | closure | lfp | gfp => exact eval_con (algebra M) η _

theorem holds_mem (x a : FOL.Term k) : FOL.holds (firstOrder M) η (mem x a) ↔
    (FOL.eval (firstOrder M) η x).1 ∈ (FOL.eval (firstOrder M) η a).2 :=
  holds_rel (algebra M) η _ _ _

theorem holds_less (x y : FOL.Term k) : FOL.holds (firstOrder M) η (less x y) ↔
    Below (reprTerm (FOL.eval (firstOrder M) η x)) (reprTerm (FOL.eval (firstOrder M) η y)) :=
  holds_rel (algebra M) η _ _ _

theorem holds_subset (a b : FOL.Term k) : FOL.holds (firstOrder M) η (subset a b) ↔
    (FOL.eval (firstOrder M) η a).2 ⊆ (FOL.eval (firstOrder M) η b).2 := by
  simp only [subset, FOL.holds, holds_mem, FOL.eval_shift]
  exact ⟨fun h x => h (x, ∅), fun h x a => h a⟩

variable (ρ : Fin 0 → (firstOrder M).carrier)

theorem holds_mono (f : MapExp) : FOL.holds (firstOrder M) ρ (mono f) ↔ Monotone (f.denote M) := by
  simp only [mono, FOL.holds, holds_subset, eval_map]
  exact ⟨fun h x y => h (setBox x) (setBox y), fun h x y a => h a⟩

theorem holds_member (x : Term) (a : SetExp) :
    FOL.holds (firstOrder M) ρ (member x a) ↔ cls x ∈ a.denote M := by
  rw [member, holds_mem, eval_quote, eval_set]; rfl

theorem holds_equal (s t : Term) : FOL.holds (firstOrder M) ρ (equal s t) ↔ Equiv s t := by
  rw [equal, FOL.holds, eval_quote, eval_quote]; exact obj_eq

theorem holds_po (s t : Term) : FOL.holds (firstOrder M) ρ (po s t) ↔ Below s t := by
  rw [po, holds_less, eval_quote, eval_quote]; exact repr_below _ _

theorem holds_setEq (a b : SetExp) :
    FOL.holds (firstOrder M) ρ (setEq a b) ↔ a.denote M = b.denote M := by
  rw [setEq, FOL.holds, eval_set, eval_set]; exact setBox_eq

theorem holds_included (a b : SetExp) :
    FOL.holds (firstOrder M) ρ (included a b) ↔ a.denote M ⊆ b.denote M := by
  rw [included, holds_subset, eval_set, eval_set]; rfl

theorem valid_seq (p : FOL.Formula 0) : sat M (seq p) ↔ FOL.holds (firstOrder M) Fin.elim0 p :=
  ⟨fun h => h _ (fun _ h => (List.not_mem_nil h).elim),
    fun h η _ => (Subsingleton.elim Fin.elim0 η) ▸ h⟩

theorem valid_eval (t : Term) (v : Value) : sat M (evaluation t v) ↔ Eval t v :=
  (valid_seq M _).trans (holds_prop (algebra M) _ _)

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Lower
