module

public import Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Proofs

open Core
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {L : Labels G heads}
  {D : TypeModel} {R : Results heads} {p : TypeCtor} (q : Instance p) {s : Field H}

theorem field_apply (e : Maps L D R) (a : Label heads p s) (r : a.Ready D)
    (x : Val q.2 (a.template.erase q.1)) :
    field e q a r x = Label.mapChildren q (fun i t => e i t) a r x := by
  induction a with
  | atom | child => rfl
  | prod a b ia ib => exact congrArg₂ Prod.mk (ia r.1 x.1) (ib r.2 x.2)
  | list a ih => exact congrArg (fun f => List.map f x) (funext (ih r))
  | power d _ ih => exact funext fun j => ih r (x (d.equiv D q.1 q.2 j))
  | wrap w _ ws a ih =>
    exact congrArg (fun f => (Label.unpack q w ws a r.1 x).map f) (funext (ih r.2))

theorem field_equiv (h : L.Realizes D) (a : Label heads p s) (r : a.Ready D)
    (x : L.Value D a.form (a.context D q)) :
    field (carrier h) q a r (h.fieldEquiv q a r x) = unpack L D a.form (a.context D q) x := by
  induction a with
  | atom => rfl
  | child i ws ts => exact (carrier h i ((Label.child i ws ts).context D q)).apply_symm_apply x
  | prod a b ia ib =>
    let xy := L.pairEquiv D (a.context D q) (b.context D q) x
    exact congrArg₂ Prod.mk (ia r.1 xy.1) (ib r.2 xy.2)
  | list a ih =>
    let xs := List.equivSigmaTuple.symm (L.manyEquiv D (a.context D q) x)
    change List.map _ (List.map _ xs) = List.map _ xs
    rw [List.map_map]
    exact congrArg (fun f => List.map f xs) (funext (ih r))
  | power d a ih =>
    funext j
    exact (congrArg (field (carrier h) q a r) (h.apply_field d a q r x j)).trans
      (ih r ((L.powerEquiv D d _ x) j))
  | wrap w safe ws a ih =>
    change (Label.unpack q w ws a r.1 (h.fieldEquiv q (.wrap w safe ws a) r x)).map _ = _
    erw [h.unpack_field w safe ws a q r x, Positive.Polynomial.Layer.map_comp]
    exact congrArg (fun f => (L.wrapEquiv D w _ x).map f) (funext (ih r.2))

theorem canonical (h : L.Realizes D) : Preserves h (ctor (out L D)) (carrier h) := by
  intro i q c xs
  let ys := fun j => (h.fieldEquiv q (L.slot i c j) (h.ready i c j)).symm (xs j)
  let node := L.nodeEquiv D i q
  change carrier h i q ((carrier h i q).symm (node.symm ⟨c, ys⟩)) = _
  rw [Equiv.apply_symm_apply]
  refine congrArg (fun zs => node.symm ⟨c, zs⟩) (funext fun j => ?_)
  apply (unpack L D _ ((L.slot i c j).context D q)).injective
  erw [Equiv.apply_symm_apply, ← field_equiv q h (L.slot i c j) (h.ready i c j)]
  exact congrArg (field (carrier h) q (L.slot i c j) (h.ready i c j))
    ((h.fieldEquiv q (L.slot i c j) (h.ready i c j)).apply_symm_apply _)

end Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Proofs
