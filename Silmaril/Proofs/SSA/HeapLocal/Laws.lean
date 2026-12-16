module

public import Silmaril.SSA.HeapLocal.Strength.Thms

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X X' Y Y' Z : Obj A} (b : Bool)

theorem strength_natural (f : Hom X X') (g : Hom Y Y') :
    (strength b X Y).comp (map b (tensorMap f g)) =
      (tensorMap f (map b g)).comp (strength b X' Y') := by
  refine Hom.ext fun p => Local.ext rfl ?_
  let q := tensorMap f (map b g) p
  rcases Out.fresh p.snd.run (supp (𝔸 := A) p.fst) with e | ⟨B, y, e, h⟩
  · exact (map_fail _ (strength_fail p e)).trans (strength_fail q (map_fail g e)).symm
  · have h' := h.mono_right (supp_map_subset f f.map_smul p.fst)
    refine (map_ok (tensorMap f g) (strength_ok p e h)).trans ?_
    refine Eq.trans ?_ (strength_ok q (map_ok g e) h').symm
    exact congrArg (Out.ok B) (Split.Pair.ext rfl rfl)

/-- (S1) Compatibility with the left unitor. -/
theorem strength_unitor (Y : Obj A) :
    (strength b (HeapSlice.unit A (Heap A)) Y).comp (map b ((laws A (Heap A)).leftUnitor Y).hom) =
      ((laws A (Heap A)).leftUnitor (T b Y)).hom := by
  let l := (laws A (Heap A)).leftUnitor
  refine Hom.ext fun p => Local.ext ((l (T b Y)).hom.map_fp p).symm ?_
  rcases Out.fresh p.snd.run (supp (𝔸 := A) p.fst) with e | ⟨B, y, e, h⟩
  · exact (map_fail (l Y).hom (strength_fail p e)).trans e.symm
  · exact (map_ok (l Y).hom (strength_ok p e h)).trans e.symm

/-- (S2) Compatibility with reassociation. -/
theorem strength_assoc (X Y Z : Obj A) :
    (strength b (tensor X Y) Z).comp (map b (reassoc X Y Z)) =
      ((reassoc X Y (T b Z)).comp (tensorMap (Hom.id X) (strength b Y Z))).comp
        (strength b X (tensor Y Z)) := by
  refine Hom.ext fun p => Local.ext rfl ?_
  let q := reassoc X Y (T b Z) p
  let r := tensorMap (Hom.id X) (strength b Y Z) q
  rcases Out.fresh p.snd.run (supp (𝔸 := A) p.fst) with e | ⟨B, z, e, h⟩
  · exact (map_fail _ (strength_fail p e)).trans (strength_fail r (strength_fail q.snd e)).symm
  · have hx := h.mono_right (supp_map_subset (fun a : tensor X Y => a.fst) (fun _ _ => rfl) p.fst)
    have hy := h.mono_right (supp_map_subset (fun a : tensor X Y => a.snd) (fun _ _ => rfl) p.fst)
    refine (map_ok (reassoc X Y Z) (strength_ok p e h)).trans ?_
    refine Eq.trans ?_ (strength_ok r (strength_ok q.snd e hy) hx).symm
    exact congrArg (Out.ok B) (Split.Pair.ext rfl (Split.Pair.ext rfl rfl))

/-- (S3) Compatibility with the monad unit. -/
theorem strength_unit (X Y : Obj A) :
    (tensorMap (Hom.id X) (HeapLocal.unit b Y)).comp (strength b X Y) = HeapLocal.unit b (tensor X Y) := by
  refine Hom.ext fun p => Local.ext rfl ?_
  let q := tensorMap (Hom.id X) (HeapLocal.unit b Y) p
  refine (strength_ok q (B := ∅) (y := p.snd) rfl (Finset.disjoint_empty_left _)).trans ?_
  exact congrArg (Out.ok ∅) (Split.Pair.ext rfl rfl)

/-- (S4) Compatibility with Kleisli extension, including partial computations. -/
theorem strength_extend (X : Obj A) (f : Hom Y (T b Z)) :
    (tensorMap (Hom.id X) (extend f)).comp (strength b X Z) =
      (strength b X Y).comp (extend ((tensorMap (Hom.id X) f).comp (strength b X Z))) := by
  refine Hom.ext fun p => Local.ext rfl ?_
  let g := (tensorMap (Hom.id X) f).comp (strength b X Z)
  let q := tensorMap (Hom.id X) (extend f) p
  rcases Out.fresh p.snd.run (supp (𝔸 := A) p.fst) with e | ⟨B, y, e, h⟩
  · exact (strength_fail q (extend_fail f e)).trans (extend_fail g (strength_fail p e)).symm
  · let w := pair p.fst y (fresh_sep p.join.1 e (h.mono_right (dom_support X p.fst)))
    let r := tensorMap (Hom.id X) f w
    have e₁ : q.snd.run = Out.hide B (f y).run := extend_ok f e
    have e₂ : (extend g (strength b X Y p)).run = Out.hide B (strength b X Z r).run :=
      extend_ok g (strength_ok p e h)
    refine Eq.trans ?_ e₂.symm
    rcases Out.fresh (f y).run (supp (𝔸 := A) p.fst) with ef | ⟨D, z, ef, hd⟩
    · rw [ef, Out.hide_fail] at e₁
      rw [strength_fail r ef, Out.hide_fail]
      exact strength_fail q e₁
    · rw [ef, Out.hide_ok] at e₁
      rw [strength_ok r ef hd, Out.hide_ok]
      exact strength_ok q e₁ (Finset.disjoint_union_left.mpr ⟨h, hd⟩)

end Silmaril.SSA.HeapLocal.Proofs
