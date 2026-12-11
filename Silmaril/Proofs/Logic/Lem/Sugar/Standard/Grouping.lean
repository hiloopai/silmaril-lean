module
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Extract the original do result evidence from arbitrary file hooks -/

public section
namespace Silmaril.Logic.Lem.Sugar.Standard.Proofs

open Core Elaboration

theorem doAgreement {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {δ : Shape.Locals Γ} {hook : GroupExpressionHook w} {fuel s m bs r hint key}
    {u : Synth w ns ps ls Γ (.doBlock m bs r)}
    (ok : synthGroup w hook ns ps fuel ls Γ δ ⟨s,.doBlock m bs r⟩ hint (some key) = .ok u)
    (amb : ¬TupleShape.clear u.1) : Shape.Grouping w ns ps ls Γ δ (.doBlock m bs r) key := by
  cases fuel with
  | zero => cases ok
  | succ fuel =>
    let T := Synth w ns ps ls Γ (.doBlock m bs r)
    have get {x : Check T} {f : T → Check T} (h : x.bind f = .ok u) : ∃ t, f t = .ok u := by
      cases x with
      | error _ => cases h
      | ok t => exact ⟨t, h⟩
    rw [synthGroup] at ok
    obtain ⟨t, h⟩ := get ok
    dsimp only at h
    cases hk : Shape.keyAt t.1 key with
    | none => simp [hk, reject] at h
    | some k =>
      cases hc : TupleShape.clear t.1 with
      | true =>
        simp [hk, hc] at h
        exact (amb ((Except.ok.inj h) ▸ hc)).elim
      | false =>
        cases hv : Shape.readExpected w ns ps ls Γ δ (fuel+1) (.doBlock m bs r) t.1 (some k) with
        | none => simp [hk, hc, hv, passesGrouping, reject] at h; cases h
        | some v =>
          by_cases he : v.val.val = key
          · exact he ▸ v.property
          · simp [hk, hc, hv, he, reject] at h; cases h

end Silmaril.Logic.Lem.Sugar.Standard.Proofs
