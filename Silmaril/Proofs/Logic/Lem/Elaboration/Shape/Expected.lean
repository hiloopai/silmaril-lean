module
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

public section
namespace Silmaril.Logic.Lem.Elaboration.Shape.Proofs
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Core.Ctx ps.length ls.length}
    {δ : Locals Γ} {hook : GroupExpressionHook w} {e : Surface.Expr}

theorem expected {fuel hint key} {u : Synth w ns ps ls Γ e.val}
    (ok : synthGroup w hook ns ps fuel ls Γ δ e hint (some key) = .ok u)
    (checked : ∀ b, passesGrouping b e.val key = false) :
    TupleShape.Valid key ∧ TupleShape.lower key = u.1 ∧ Grouping w ns ps ls Γ δ e.val key := by
  cases fuel with
  | zero => cases ok
  | succ fuel =>
    let T := Synth w ns ps ls Γ e.val
    have get {x : Check T} {f : T → Check T} (h : x.bind f = .ok u) : ∃ t, f t = .ok u := by
      cases x with
      | error _ => cases h
      | ok t => exact ⟨t, h⟩
    rw [synthGroup] at ok
    obtain ⟨t, h⟩ := get ok
    dsimp only at h
    by_cases valid : TupleShape.Valid key ∧ TupleShape.lower key = t.1
    · let k : TupleShape.Key t.1 := ⟨key, valid⟩
      have hk : keyAt t.1 key = some k := dite_eq_left valid
      cases hc : TupleShape.clear t.1 with
      | true =>
        simp [hk, hc] at h
        cases Except.ok.inj h
        have eq : key = u.1 := congrArg Subtype.val (k.eq_of_clear hc)
        exact ⟨valid.1, valid.2, .clear (eq.symm ▸ hc)⟩
      | false =>
        cases hv : readExpected w ns ps ls Γ δ (fuel+1) e.val t.1 (some k) with
        | none => simp [hk, hc, hv, checked, reject] at h; cases h
        | some v =>
          by_cases he : v.val.val = key
          · simp [hk, hc, hv, he] at h
            cases Except.ok.inj h
            exact ⟨valid.1, valid.2, he ▸ v.property⟩
          · simp [hk, hc, hv, he, reject] at h; cases h
    · have hk : keyAt t.1 key = none := dite_eq_right valid
      simp [hk, reject] at h

end Silmaril.Logic.Lem.Elaboration.Shape.Proofs
