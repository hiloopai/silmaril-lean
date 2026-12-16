module

public import Silmaril.SSA.HeapLocal.KTensor.Thms

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {b : Bool} {X X' Y Y' Z Z' : Obj A}

theorem ctx_unitor (f : Arr b X Y) :
    kc (ctx (HeapSlice.unit A (Heap A)) f) (ret b ((laws A (Heap A)).leftUnitor Y).hom) =
      kc (ret b ((laws A (Heap A)).leftUnitor X).hom) f := by
  rw [ret_kc]
  exact congrArg (tensorMap (Hom.id _) f).comp (strength_unitor b Y)

theorem rctx_unitor (f : Arr b X Y) :
    kc (rctx f (HeapSlice.unit A (Heap A))) (ret b ((laws A (Heap A)).rightUnitor Y).hom) =
      kc (ret b ((laws A (Heap A)).rightUnitor X).hom) f := by
  let I := HeapSlice.unit A (Heap A)
  let l := (laws A (Heap A)).leftUnitor
  rw [rctx_swap, kc_assoc, kc_assoc, ret_ret]
  change kc (ret b (swap X I)) (kc (ctx I f) (ret b (l Y).hom)) = _
  rw [ctx_unitor, ← kc_assoc, ret_ret]
  rfl

private theorem third (X Y : Obj A) (f : Arr b Z Z') :
    kc (ctx (tensor X Y) f) (ret b (reassoc X Y Z')) =
      kc (ret b (reassoc X Y Z)) (ctx X (ctx Y f)) := by
  rw [ret_kc]
  refine (congrArg (tensorMap (Hom.id (tensor X Y)) f).comp (strength_assoc b X Y Z')).trans ?_
  have e : (tensorMap (Hom.id (tensor X Y)) f).comp (reassoc X Y (T b Z')) =
      (reassoc X Y Z).comp (tensorMap (Hom.id X) (tensorMap (Hom.id Y) f)) :=
    Hom.ext fun _ => Split.Pair.ext rfl (Split.Pair.ext rfl rfl)
  exact congrArg (fun u => (u.comp (tensorMap (Hom.id X) (strength b Y Z'))).comp
    (strength b X (tensor Y Z'))) e

private theorem first (f : Arr b X X') (Y Z : Obj A) :
    kc (rctx (rctx f Y) Z) (ret b (reassoc X' Y Z)) =
      kc (ret b (reassoc X Y Z)) (rctx f (tensor Y Z)) := by
  rw [ret_kc]
  refine Hom.ext fun p => Local.ext rfl ?_
  let q := reassoc X Y Z p
  let u := tensorMap f (Hom.id Y) p.fst
  let v := tensorMap (rctx f Y) (Hom.id Z) p
  let w := tensorMap f (Hom.id (tensor Y Z)) q
  rcases Out.fresh u.fst.run (supp u.snd ∪ supp v.snd ∪ supp w.snd) with e | ⟨B, x, e, h⟩
  · exact (map_fail _ (costrength_fail v (costrength_fail u e))).trans (costrength_fail w e).symm
  · simp only [Finset.disjoint_union_right] at h
    refine (map_ok (reassoc X' Y Z) (costrength_ok v (costrength_ok u e h.1.1) h.1.2)).trans ?_
    refine Eq.trans ?_ (costrength_ok w e h.2).symm
    exact congrArg (Out.ok B) (Split.Pair.ext rfl (Split.Pair.ext rfl rfl))

private theorem middle (X : Obj A) (g : Arr b Y Y') (Z : Obj A) :
    kc (rctx (ctx X g) Z) (ret b (reassoc X Y' Z)) =
      kc (ret b (reassoc X Y Z)) (ctx X (rctx g Z)) := by
  rw [ret_kc]
  refine Hom.ext fun p => Local.ext rfl ?_
  let q := reassoc X Y Z p
  let u := tensorMap (Hom.id X) g p.fst
  let v := tensorMap (ctx X g) (Hom.id Z) p
  let w := tensorMap g (Hom.id Z) q.snd
  let a := tensorMap (Hom.id X) (rctx g Z) q
  rcases Out.fresh u.snd.run (supp u.fst ∪ supp v.snd) with e | ⟨B, y, e, h⟩
  · exact (map_fail _ (costrength_fail v (strength_fail u e))).trans (strength_fail a (costrength_fail w e)).symm
  · obtain ⟨h, k⟩ := Finset.disjoint_union_right.mp h
    refine (map_ok (reassoc X Y' Z) (costrength_ok v (strength_ok u e h) k)).trans ?_
    refine Eq.trans ?_ (strength_ok a (costrength_ok w e k) h).symm
    exact congrArg (Out.ok B) (Split.Pair.ext rfl (Split.Pair.ext rfl rfl))

theorem ktensor_assoc (f : Arr b X X') (g : Arr b Y Y') (h : Arr b Z Z') :
    kc (ktensor (ktensor f g) h) (ret b (reassoc X' Y' Z')) =
      kc (ret b (reassoc X Y Z)) (ktensor f (ktensor g h)) := by
  simp only [ktensor_right_left, rctx_kc, ctx_kc, kc_assoc]
  rw [third, ← kc_assoc (rctx (ctx _ g) _), middle, kc_assoc,
    ← kc_assoc (rctx (rctx f _) _), first, kc_assoc]

end Silmaril.SSA.HeapLocal.Proofs
