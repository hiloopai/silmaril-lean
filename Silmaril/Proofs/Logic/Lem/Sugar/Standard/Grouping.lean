module
public import Silmaril.Logic.Lem.Elaboration.Shape.Thms

public section
namespace Silmaril.Logic.Lem.Sugar.Standard.Proofs
open Core Elaboration
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {δ : Shape.Locals Γ} {es : List Surface.Expr} {a : Ty ps.length}

private theorem items {k} (group : Shape.Grouping w ns ps ls Γ δ (.set es) k) (eq : k = Sets.ty a) :
    ∀ i, Shape.Grouping w ns ps ls Γ δ (es.get i).val a := by
  by_cases hc : TupleShape.clear a
  · exact fun _ => .clear hc
  cases group with
  | clear h => simp [eq, Sets.ty, TupleShape.clear, hc] at h
  | set hs =>
    rename_i b
    have same : b = a := congrFun (eq_of_heq (Ty.named.inj eq).2.2) 0
    subst b
    cases es with
    | nil => exact fun i => i.elim0
    | cons e rest =>
      obtain ⟨head, tail⟩ := (Shape.Grouping.list_iff hc).mp hs
      exact Fin.cases head tail

theorem setAgreement {hook : GroupExpressionHook w} {fuel s hint}
    {u : Synth w ns ps ls Γ (.set es)}
    (ok : synthGroup w hook ns ps fuel ls Γ δ ⟨s,.set es⟩ hint (some (Sets.ty a)) = .ok u) :
    TupleShape.Valid a ∧ u.1 = Sets.ty (TupleShape.lower a) ∧
      ∀ i, Shape.Grouping w ns ps ls Γ δ (es.get i).val a := by
  obtain ⟨valid, carrier, group⟩ := synthGroup_expected ok (fun _ => rfl)
  exact ⟨by simpa [Sets.ty, TupleShape.Valid, TupleShape.allowed] using valid, carrier.symm, items group rfl⟩

end Silmaril.Logic.Lem.Sugar.Standard.Proofs
