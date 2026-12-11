module

public import Silmaril.Logic.Lem.Elaboration.Expression.Check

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

theorem listAgreement {hook : GroupExpressionHook w} {fuel hint span x y xs}
    {a : Ty ps.length} {c : Checked w ns ps ls Γ (.list (x :: y :: xs)) (.list a)}
    (ok : synthGroup w hook ns ps fuel ls Γ δ ⟨span, .list (x :: y :: xs)⟩ hint none = .ok ⟨.list a, c⟩)
    (amb : ¬ TupleShape.clear a) :
    ∃ item : TupleShape.Key a, Grouping w ns ps ls Γ δ x.val item.val ∧
      ∀ i, Grouping w ns ps ls Γ δ ((y :: xs).get i).val item.val := by
  cases fuel with
  | zero => cases ok
  | succ fuel =>
    let e : Surface.Expr := ⟨span, .list (x :: y :: xs)⟩
    have get : ∃ v, checkListKeys (fuel+1) δ e v = .ok ⟨.list a, c⟩ := by
      have bind (r : Check (Synth w ns ps ls Γ e.val))
          (h : r.bind (checkListKeys (fuel+1) δ e) = .ok ⟨.list a, c⟩) :
          ∃ v, checkListKeys (fuel+1) δ e v = .ok ⟨.list a, c⟩ := by
        cases r with
        | error _ => cases h
        | ok v => exact ⟨v, h⟩
      rw [synthGroup] at ok
      exact bind _ ok
    obtain ⟨v, h⟩ := get
    simp only [checkListKeys, e, Bool.true_and] at h
    split at h
    · cases h
    · rename_i readOK
      cases Except.ok.inj h
      cases hk : c.shape (read (fuel+1)) δ with
      | none => simp [TupleShape.clear, amb, hk] at readOK
      | some key => exact items key.property key.val.property.1 key.val.property.2 amb

end Silmaril.Logic.Lem.Elaboration.Shape.Proofs
