module

public import Silmaril.SSA.HeapSlice.Truth

public section

namespace Silmaril.SSA.HeapSlice.Proofs

open _root_.SSA.Nom CategoryTheory Limits

variable {A W : Type} [Nominal A W] {U X : Family A W}
  (m : U ⟶ X) [Mono m] (c : X ⟶ omega A W)

theorem classifies :
    IsPullback m (footprint U) c (truth A W) ↔ test c = Predicate.range m := by
  constructor
  · intro pb
    apply Predicate.ext
    intro x
    constructor
    · intro hx
      have e : c x = truth A W (X.fp x) := Prod.ext (Hom.map_fp c x) hx
      obtain ⟨u, h, _⟩ := PB.lifts _ _ pb e
      exact ⟨u, h⟩
    · rintro ⟨u, rfl⟩
      exact congrArg Prod.snd (congr_apply pb.w u)
  · intro h
    have comm : m ≫ c = footprint U ≫ truth A W := by
      refine Hom.ext fun u => Prod.ext (Hom.map_fp (m ≫ c) u) ?_
      change test c (m u)
      rw [h]; exact ⟨u, rfl⟩
    have hits (s : PullbackCone c (truth A W)) (y : s.pt) : Predicate.range m (s.fst y) := by
      rw [← h]
      exact congrArg Prod.snd (congr_apply s.condition y)
    apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ comm)
    refine PullbackCone.IsLimit.mk comm (fun s => liftThrough m s.fst (hits s)) ?_ ?_ ?_
    · exact fun _ => liftThrough_comp ..
    · exact fun _ => (eq_footprint ..).trans (eq_footprint ..).symm
    · exact fun _ _ h _ => (cancel_mono m).mp (h.trans (liftThrough_comp ..).symm)

end Silmaril.SSA.HeapSlice.Proofs
