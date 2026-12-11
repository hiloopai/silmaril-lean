module

public import Silmaril.Logic.Isabelle.HOL.Native.Optional.Thms
public import Silmaril.Logic.Lem.Library.Structural.Thms

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Maybe.Proofs

open Library.Structural
open Isabelle.HOL.Native
open HOLLight

universe u

/-- Agreement on the image alone cannot preserve uniqueness. -/
theorem unique_image {X : Type} {A : Carrier.{u}} (i : X ↪ A.val)
    (p : X → Bool) (q : A → Carrier.bool.{u})
    (agree : ∀ x, p x = true ↔ Carrier.Truth (q (i x)))
    (support : ∀ y, Carrier.Truth (q y) → ∃ x, i x = y) :
    Optional.unique A q = Optional.rep A ((Description.unique p).map i) := by
  funext y
  apply Carrier.bool_ext
  rw [Optional.unique_iff, Optional.rep_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨hy, one⟩
    obtain ⟨x, rfl⟩ := support y hy
    refine ⟨x, (Description.some_iff p x).mpr ⟨(agree x).mpr hy, ?_⟩, rfl⟩
    exact fun z hz => i.injective (one (i z) ((agree z).mp hz))
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hp, one⟩ := (Description.some_iff p x).mp hx
    refine ⟨(agree x).mp hp, fun z hz => ?_⟩
    obtain ⟨w, rfl⟩ := support z hz
    exact congrArg i (one w ((agree w).mpr hz))

theorem at_key {v : Elaboration.Frame} (ok : Description.Realized v) (c : v.frag.Const descriptionScheme)
    (found : v.lookup Description.key = some ⟨descriptionScheme, c⟩) :
    ∃ (old : List Core.TypeCtor) (layout : (Library.Structural.Maybe.group old).Realizes v.types),
      v.runtime descriptionScheme c = Description.meaning layout := by
  obtain ⟨k, lay, sym, hk, law⟩ := ok
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (hk.symm.trans found))).2
  exact ⟨k, lay, law⟩

theorem extra_witness :
    ∃ (i : Unit ↪ Carrier.bool.{0}.val) (p : Unit → Bool) (q : Carrier.bool.{0} → Carrier.bool.{0}),
      (∀ x, p x = true ↔ Carrier.Truth (q (i x))) ∧
      Optional.unique Carrier.bool q ≠ Optional.rep Carrier.bool ((Description.unique p).map i) := by
  let i : Unit ↪ Carrier.bool.{0}.val := ⟨fun _ => .up false, fun _ _ _ => Subsingleton.elim _ _⟩
  let p := fun _ : Unit => true
  let q := fun _ : Carrier.bool.{0} => Carrier.truth.{0}
  refine ⟨i, p, q, fun _ => iff_of_true rfl Carrier.truth_truth, fun he => ?_⟩
  have hs := (Description.some_iff p ()).mpr ⟨rfl, fun _ _ => Subsingleton.elim _ _⟩
  have bad : Carrier.Truth (Optional.unique Carrier.bool q (.up false)) := by
    rw [he, hs, Optional.rep_iff]
    rfl
  have same := ((Optional.unique_iff _ _ _).mp bad).2 (.up true) Carrier.truth_truth
  exact Bool.false_ne_true (congrArg ULift.down same)

end Silmaril.Logic.Lem.ToIsabelle.Maybe.Proofs
