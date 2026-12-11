module

public import Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Proofs

open Core
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {L : Labels G heads}
  {D : TypeModel} {R : Results heads} {p : TypeCtor} (q : Instance p) {s : Field H}

theorem field_apply (e : Maps D R) (a : Label heads p s) (x : Val q.2 (a.template.erase q.1)) :
    field e q a x = Label.mapChildren q (fun i r => e i r) a x := by
  induction a with
  | atom | child => rfl
  | prod a b ia ib => exact congrArg₂ Prod.mk (ia x.1) (ib x.2)
  | list a ih => exact congrArg (fun f => List.map f x) (funext ih)

theorem field_equiv (h : L.Realizes D) (a : Label heads p s) (x : L.Value D s (a.context D q)) :
    field (carrier h) q a (h.fieldEquiv q a x) = unpack L D s (a.context D q) x := by
  induction a with
  | atom => rfl
  | child i ws ts => exact (carrier h i ((Label.child i ws ts).context D q)).apply_symm_apply x
  | prod a b ia ib =>
    let xy := L.pairEquiv D (a.context D q) (b.context D q) x
    exact congrArg₂ Prod.mk (ia xy.1) (ib xy.2)
  | list a ih =>
    let xs := List.equivSigmaTuple.symm (L.manyEquiv D (a.context D q) x)
    change List.map _ (List.map _ xs) = List.map _ xs
    rw [List.map_map]
    exact congrArg (fun f => List.map f xs) (funext ih)

theorem canonical (h : L.Realizes D) : Preserves h (ctor (out L D)) (carrier h) := by
  intro i q c xs
  let ys := fun j => (h.fieldEquiv q (L.slot i c j)).symm (xs j)
  let node := L.nodeEquiv D i q
  change carrier h i q ((carrier h i q).symm (node.symm ⟨c, ys⟩)) = _
  rw [Equiv.apply_symm_apply]
  refine congrArg (fun zs => node.symm ⟨c, zs⟩) (funext fun j => ?_)
  apply (unpack L D _ ((L.slot i c j).context D q)).injective
  erw [Equiv.apply_symm_apply, ← field_equiv q h (L.slot i c j)]
  exact congrArg (field (carrier h) q (L.slot i c j)) ((h.fieldEquiv q (L.slot i c j)).apply_symm_apply _)

end Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Proofs
