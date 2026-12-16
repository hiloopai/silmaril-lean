module

public import Silmaril.SSA.HeapLocal.KTensor.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {b : Bool} {X X' X'' Y Y' Y'' : Obj A}

theorem rctx_kc (f : Arr b X X') (g : Arr b X' X'') (Y : Obj A) :
    rctx (kc f g) Y = kc (rctx f Y) (rctx g Y) := by
  simp only [rctx_swap, ctx_kc, kc_assoc]
  rw [← kc_assoc (ret b (swap Y X')), cancel_swap, unit_kc]

theorem ktensor_right_left (f : Arr b X X') (g : Arr b Y Y') :
    ktensor f g = kc (rctx f Y) (ctx X' g) := by
  refine Hom.ext fun p => Local.ext rfl ?_
  let q := tensorMap f g p
  let r := tensorMap f (Hom.id Y) p
  rcases Out.fresh (f p.fst).run (supp p.snd) with e | ⟨B, x, e, h⟩
  · exact (parallel_fail q (.inl e)).1.trans (extend_fail (ctx X' g) (costrength_fail r e)).symm
  · have h' := h.mono_right (supp_map_subset g g.map_smul p.snd)
    refine (extend_ok (strength b X' Y') (costrength_ok q e h')).trans ?_
    refine Eq.trans ?_ (extend_ok (ctx X' g) (costrength_ok r e h)).symm
    rfl

theorem ktensor_left_right (f : Arr b X X') (g : Arr b Y Y') :
    ktensor f g = kc (ctx X g) (rctx f Y') := by
  unfold ktensor
  rw [commutative]
  refine Hom.ext fun p => Local.ext rfl ?_
  let q := tensorMap f g p
  let r := tensorMap (Hom.id X) g p
  rcases Out.fresh (g p.snd).run (supp p.fst) with e | ⟨D, y, e, h⟩
  · exact (parallel_fail q (.inr e)).2.trans (extend_fail (rctx f Y') (strength_fail r e)).symm
  · have h' := h.mono_right (supp_map_subset f f.map_smul p.fst)
    refine (extend_ok (costrength b X' Y') (strength_ok q e h')).trans ?_
    refine Eq.trans ?_ (extend_ok (rctx f Y') (strength_ok r e h)).symm
    rfl

theorem ktensor_comp (f : Arr b X X') (g : Arr b Y Y') (h : Arr b X' X'') (k : Arr b Y' Y'') :
    kc (ktensor f g) (ktensor h k) = ktensor (kc f h) (kc g k) := by
  simp only [ktensor_right_left, rctx_kc, ctx_kc, kc_assoc]
  rw [← kc_assoc (ctx _ g), ← ktensor_left_right, ktensor_right_left, kc_assoc]

theorem rctx_braid (f : Arr b X X') (Y : Obj A) :
    kc (rctx f Y) (ret b (swap X' Y)) = kc (ret b (swap X Y)) (ctx Y f) := by
  rw [rctx_swap, kc_assoc, kc_assoc, cancel_swap, kc_unit]

theorem ctx_braid (X : Obj A) (g : Arr b Y Y') :
    kc (ctx X g) (ret b (swap X Y')) = kc (ret b (swap X Y)) (rctx g X) := by
  rw [rctx_swap, ← kc_assoc (ret b (swap X Y)), cancel_swap, unit_kc]

end Silmaril.SSA.HeapLocal.Proofs
