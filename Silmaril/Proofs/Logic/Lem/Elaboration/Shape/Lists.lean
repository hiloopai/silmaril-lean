module

public import Silmaril.Logic.Lem.Elaboration.Expression.Check
import Silmaril.Proofs.Logic.Lem.Elaboration.Shape.Expected

public section
namespace Silmaril.Logic.Lem.Elaboration.Shape.Proofs
open Core (Ty Ctx)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {δ : Locals Γ} {k : Ty ps.length}

private theorem items {x : Surface.Expr} {xs : List Surface.Expr} {a : Ty ps.length}
    (hk : Grouping w ns ps ls Γ δ (.list (x :: xs)) k) (valid : TupleShape.Valid k)
    (eq : TupleShape.lower k = .list a) (amb : ¬ TupleShape.clear a) :
    ∃ item : TupleShape.Key a, Grouping w ns ps ls Γ δ x.val item.val ∧
      ∀ i, Grouping w ns ps ls Γ δ (xs.get i).val item.val := by
  cases hk with
  | clear hc =>
    have same := (TupleShape.ordinary (TupleShape.clear_ordinary hc)).2
    rw [same] at eq
    exact (amb (by simpa [eq, TupleShape.clear] using hc)).elim
  | list hh ht =>
    rename_i b
    exact ⟨⟨b, valid, Ty.list.inj eq⟩, hh, ht⟩

-- Both the literal and the scoped operator require independent key
-- evidence. Share the inversion of the final check for these forms.
private theorem readAgreement {hook : GroupExpressionHook w} {fuel hint} {e : Surface.Expr}
    {u : Synth w ns ps ls Γ e.val}
    (ok : synthGroup w hook ns ps fuel ls Γ δ e hint none = .ok u)
    (need : checksListKey e.val) :
    ∃ key : TupleShape.Key u.1, Grouping w ns ps ls Γ δ e.val key.val := by
  cases fuel with
  | zero => cases ok
  | succ fuel =>
    have get (r : Check (Synth w ns ps ls Γ e.val))
        (h : r.bind (checkListKeys (fuel+1) δ e) = .ok u) :
        ∃ v, checkListKeys (fuel+1) δ e v = .ok u := by
      cases r with
      | error _ => cases h
      | ok v => exact ⟨v, h⟩
    rw [synthGroup] at ok
    simp only [need, ↓reduceIte] at ok
    obtain ⟨v, h⟩ := get _ ok
    simp only [checkListKeys, need, Bool.true_and] at h
    split at h
    · cases h
    · rename_i readOK
      cases Except.ok.inj h
      by_cases hc : TupleShape.clear u.1
      · exact ⟨TupleShape.ofClear _ hc, .clear hc⟩
      cases hk : u.2.shape (read (fuel+1)) δ with
      | none => simp [hc, hk] at readOK
      | some key => exact ⟨key.val, key.property⟩

theorem consAgreement {hook : GroupExpressionHook w} {fuel hint span h t group}
    {u : Synth w ns ps ls Γ (.cons h t)}
    (ok : synthGroup w hook ns ps fuel ls Γ δ ⟨span, .cons h t⟩ hint group = .ok u) :
    ∃ key : TupleShape.Key u.1, (∀ k ∈ group, key.val = k) ∧
      Grouping w ns ps ls Γ δ (operatorApp h ⟨h.span, "::"⟩ t) key.val := by
  cases group with
  | none =>
    obtain ⟨key, hk⟩ := readAgreement ok rfl
    exact ⟨key, by simp, Grouping.cons_iff.mp hk⟩
  | some k =>
    obtain ⟨hv, he, hg⟩ := expected ok (fun _ => rfl)
    exact ⟨⟨k, hv, he⟩, by simp, Grouping.cons_iff.mp hg⟩

theorem listAgreement {hook : GroupExpressionHook w} {fuel hint span x y xs}
    {a : Ty ps.length} {c : Checked w ns ps ls Γ (.list (x :: y :: xs)) (.list a)}
    (ok : synthGroup w hook ns ps fuel ls Γ δ ⟨span, .list (x :: y :: xs)⟩ hint none = .ok ⟨.list a, c⟩)
    (amb : ¬ TupleShape.clear a) :
    ∃ item : TupleShape.Key a, Grouping w ns ps ls Γ δ x.val item.val ∧
      ∀ i, Grouping w ns ps ls Γ δ ((y :: xs).get i).val item.val := by
  obtain ⟨key, hk⟩ := readAgreement ok rfl
  exact items hk key.property.1 key.property.2 amb

end Silmaril.Logic.Lem.Elaboration.Shape.Proofs
