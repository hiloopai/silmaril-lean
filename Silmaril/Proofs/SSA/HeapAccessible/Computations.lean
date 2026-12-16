module

public import Silmaril.SSA.HeapAccessible.Support.Thms
public import Silmaril.SSA.HeapLocal.Monad.Thms

public section

namespace Silmaril.SSA.HeapAccessible.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
open HeapLocal
variable {A H J : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  [SmallCategory J] [IsFiltered J] (F : J ⥤ Family A H) (b : Bool)

/-- Each local computation returns at most one value, lifted with its exact footprint. -/
theorem computation_lifts (t : T b (apex F)) :
    ∃ (i : J) (u : T b (F.obj i)), HeapLocal.map b (leg F i) u = t := by
  rcases Out.fresh t.run ∅ with e | ⟨B, z, e, _⟩
  · obtain ⟨i⟩ := IsFiltered.nonempty (C := J)
    let u : T b (F.obj i) := ⟨t.heap, Out.fail, .failure (failure_iff.mp (e ▸ t.valid))⟩
    exact ⟨i, u, Local.ext rfl ((map_fail (leg F i) (c := u) rfl).trans e.symm)⟩
  · obtain ⟨i, x, rfl⟩ := exists_put F z
    have hd := success_iff.mp (e ▸ t.valid)
    let u : T b (F.obj i) := ⟨t.heap, Out.ok B x, .success B x hd⟩
    exact ⟨i, u, Local.ext rfl ((map_ok (leg F i) (c := u) (B := B) (x := x) rfl).trans e.symm)⟩

theorem computation_eq_lifts (i : J) (u v : T b (F.obj i))
    (e : HeapLocal.map b (leg F i) u = HeapLocal.map b (leg F i) v) :
    ∃ (j : J) (f : i ⟶ j), HeapLocal.map b (F.map f) u = HeapLocal.map b (F.map f) v := by
  have h := congrArg Local.heap e
  change u.heap = v.heap at h
  have r := congrArg Local.run e
  rcases Out.fresh u.run ∅ with d | ⟨B, x, d, _⟩ <;>
    rcases Out.fresh v.run ∅ with c | ⟨C, y, c, _⟩
  · exact ⟨i, 𝟙 i, congrArg _ (Local.ext h (d.trans c.symm))⟩
  · rw [map_fail _ d, map_ok _ c] at r
    cases r
  · rw [map_ok _ d, map_fail _ c] at r
    cases r
  · rw [map_ok _ d, map_ok _ c] at r
    obtain ⟨j, f, hf⟩ := restriction_lifts F B C x y (Sum.inl.inj r)
    refine ⟨j, f, Local.ext h ?_⟩
    rw [map_ok _ d, map_ok _ c]
    exact congrArg Sum.inl hf

end Silmaril.SSA.HeapAccessible.Proofs
