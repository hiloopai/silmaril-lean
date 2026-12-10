module

public import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.FirstOrder.Lower

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Lower

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.CCL Computational

variable (M : Model) (ρ : Fin 0 → (firstOrder M).carrier)

private theorem as_iff (p q : Prop) : (p → q) ∧ (q → p) ↔ (p ↔ q) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private theorem eval_call (b : Body) (e x : Term) :
    FOL.eval (firstOrder M) (Fin.cons (obj x) ρ) (call b e (.var 0)) = obj (b.call e x) :=
  (eval_body M _ b e _ _).trans (body_obj b e x x)

private theorem function_test (a : SetExp) (f h : Body) (c e : Term) :
    FOL.holds (firstOrder M) ρ (functionTest a f c h e) ↔
      ∀ x, edge (a.denote M) (f.call c x) (h.call e x) := by
  constructor
  · intro k x
    have z := k (obj x)
    erw [holds_mem, eval_body, eval_call, eval_call, body_obj, eval_set] at z
    exact z
  · intro k y
    simp only [holds_mem, eval_body, call, body_obj, eval_set]
    exact k (reprTerm y)

private theorem generator_iff (q : Bool) (a : SetExp) (s t : Term) :
    FOL.holds (firstOrder M) ρ (generator q a s t) ↔ edge (gen q (a.denote M)) s t := by
  rw [gen_iff]
  cases q <;> simp only [generator, Bool.false_eq_true, ite_true, ite_false, FOL.holds,
    holds_equal, holds_member, function_test, false_implies, true_implies, and_true] <;> rfl

theorem law_sound {p} (h : Law p) : FOL.holds (firstOrder M) ρ p := by
  cases h <;>
    simp only [as_iff, FOL.holds, holds_mono, holds_setEq, holds_member,
      holds_equal, holds_included, holds_po]
  case collect x n =>
    refine Iff.symm ((holds_pred (algebra M) ρ _ _).trans ?_)
    change M.pred n (FOL.eval (firstOrder M) ρ (quote x)).1 ↔ _
    rw [eval_quote]; rfl
  case extension a b =>
    simp only [holds_mem, eval_set]
    exact ⟨fun h _ => h ▸ Iff.rfl, fun h => Set.ext fun x => h (x, ∅)⟩
  case empty => exact id
  case singleton => exact cls_eq
  case cup | cap | compl => rfl
  case lfp_def x f =>
    simp only [holds_subset, holds_mem, eval_map, eval_quote]
    exact ⟨fun h y k => (show lfp (f.denote M) ⊆ y.2 from sInf_le k) h,
      fun h a ha => h (setBox a) ha⟩
  case gfp_def x f =>
    simp only [holds_subset, holds_mem, eval_map, eval_quote]
    exact ⟨fun ⟨a, ha, hx⟩ => ⟨setBox a, ha, hx⟩, fun ⟨y, hy, hx⟩ => ⟨y.2, hy, hx⟩⟩
  case lfp_tarski => exact lfp_Tarski
  case gfp_tarski => exact gfp_Tarski
  case induct => exact fun hx m h => induct m h hx
  case coinduct => exact fun hx h => coinduct h hx
  case coinduct2 => exact fun hx h m => coinduct2 m h hx
  case coinduct3 => exact fun hx h m => coinduct3 m h hx
  case generator q a s t => exact (generator_iff M ρ q a s t).symm
  case gen_mono q => exact gen_mono q
  case gen_bit q a b => exact ⟨_, _, rfl, .inr ⟨.bit b, .bit b, rfl, rfl, rfl⟩⟩
  case gen_pair q a x y x' y' =>
    exact fun h k => ⟨_, _, rfl, .inr ⟨.pair x y, .pair x' y', rfl, rfl, h, k⟩⟩
  case gen_lam q a f c h e =>
    intro k
    exact ⟨_, _, rfl, .inr ⟨.lam f c, .lam h e, rfl, rfl, (function_test M ρ a f h c e).mp k⟩⟩
  case po_bot => exact ⟨_, _, rfl, .inl ⟨rfl, by simp⟩⟩
  case eq_bot => exact ⟨_, _, rfl, .inl ⟨rfl, fun _ => rfl⟩⟩
  case po_refl => exact Below.refl _
  case po_trans => exact Below.trans
  case po_cong => exact fun h => compatible _ (.refl _) h h
  case po_abstractn f c h e =>
    intro k
    apply values_below (v := .lam f c) (w := .lam h e)
    intro x
    have z := k (obj x)
    erw [holds_less, eval_call, eval_call, repr_below] at z
    exact z
  case eq_iff => exact eq_iff
  case PO_iff => exact PO_iff
  case EQ_iff => exact EQ_iff
  case caseB => exact case_beta _ _ _ _ _ _
  case caseBbot => exact case_bot _ _ _ _ _
  case apply_def => exact .of_eval fun _ => apply_iff _ _
  case applyB => exact app_beta _ _ _
  case distinct v => exact v.not_bot
  case minimal t => exact Below.minimal t

private theorem eval_project {k} (η : Fin k → (firstOrder M).carrier) (x : FOL.Term k) :
    FOL.eval (firstOrder M) η (project x) = ((FOL.eval (firstOrder M) η x).1, ∅) :=
  (eval_body M η .x .tt x x).trans (Prod.ext (Quotient.out_eq _) rfl)

private theorem eval_cup {k} (η : Fin k → (firstOrder M).carrier) (a b : FOL.Term k) :
    FOL.eval (firstOrder M) η (binary Symbol.cup a b) =
      setBox ((FOL.eval (firstOrder M) η a).2 ∪ (FOL.eval (firstOrder M) η b).2) :=
  eval_binary (algebra M) η _ _ _

theorem collection_sound {k} (η : Fin k → (firstOrder M).carrier) {p : FOL.Formula k}
    (h : Collection p) : FOL.holds (firstOrder M) η p := by
  cases h <;> simp only [as_iff, FOL.holds, holds_mem, holds_subset, eval_project,
    eval_set, eval_map, eval_quote, eval_cup, FOL.eval_shift]
  case cup | compl => rfl
  case empty => exact id
  case collect x n => exact (holds_pred (algebra M) η (Symbol.test n) x).symm
  case extension a b =>
    erw [setBox_eq]
    simp only [MapExp.denote, id_eq]
    exact ⟨fun h _ => h ▸ Iff.rfl, fun h => Set.ext fun x => h (x, ∅)⟩
  case singleton => exact ⟨fun h => Prod.ext h rfl, congrArg Prod.fst⟩
  case cap x a b => erw [eval_binary (algebra M)]; rfl
  case lfp =>
    exact ⟨fun h y k => (show lfp _ ⊆ y.2 from sInf_le k) h, fun h a ha => h (setBox a) ha⟩
  case gfp =>
    exact ⟨fun ⟨a, ha, hx⟩ => ⟨setBox a, ha, hx⟩, fun ⟨y, hy, hx⟩ => ⟨y.2, hy, hx⟩⟩
  case closure =>
    exact ⟨fun h y k => (show lfp _ ⊆ y.2 from sInf_le k) h, fun h a ha => h (setBox a) ha⟩

theorem locallySound : system.LocallySound sat := by
  intro M r ps j h k
  cases h with
  | fol h => exact FOL.locallySound _ _ _ _ h k
  | extra h =>
    cases h with
    | law h => exact (valid_seq M _).mpr (law_sound M _ h)
    | collection h => exact fun η _ => collection_sound M η h
    | value v => exact (valid_eval M _ _).mpr v.eval
    | cases =>
      simp only [List.forall_mem_cons, valid_eval] at k
      exact (valid_eval M _ _).mpr (.cases k.1 k.2.1)
    | app =>
      simp only [List.forall_mem_cons, valid_eval] at k
      exact (valid_eval M _ _).mpr (.app k.1 k.2.1)

theorem eval_derives {t v} (e : Eval t v) : system.derives [] (evaluation t v) := by
  induction e with
  | bit b => exact fact (.value (.bit b))
  | pair x y => exact fact (.value (.pair x y))
  | lam b c => exact fact (.value (.lam b c))
  | @app f x b c w _ _ h k =>
    exact infer (.extra (.app f x b c w)) (by simpa using And.intro h k)
  | @cases t d e p l c v w _ _ h k =>
    exact infer (.extra (.cases t d e p l c v w)) (by simpa using And.intro h k)

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Lower
