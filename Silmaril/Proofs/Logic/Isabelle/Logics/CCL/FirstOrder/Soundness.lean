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
  case gen_mono q => exact gen_mono q
  case gen_bit q a b => exact ⟨_, _, rfl, .inr ⟨.bit b, .bit b, rfl, rfl, rfl⟩⟩
  case gen_pair q a x y x' y' =>
    exact fun h k => ⟨_, _, rfl, .inr ⟨.pair x y, .pair x' y', rfl, rfl, h, k⟩⟩
  case gen_lam q a f c h e =>
    intro k
    refine ⟨_, _, rfl, .inr ⟨.lam f c, .lam h e, rfl, rfl, fun x => ?_⟩⟩
    have z := k (obj x)
    erw [holds_mem, eval_body, eval_call, eval_call, body_obj, eval_set] at z
    exact z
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

theorem locallySound : system.LocallySound sat := by
  intro M r ps j h k
  cases h with
  | fol h => exact FOL.locallySound _ _ _ _ h k
  | extra h =>
    cases h with
    | law h => exact (valid_seq M _).mpr (law_sound M _ h)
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
