module

public import Silmaril.SSA.ResumptionModel.Fixed.Defs

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u

variable {𝔸 P L Fml X Y Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem renames_map {π : FinPerm 𝔸} (f : Arrow 𝔸 X Y) {a b : Seg.NObs 𝔸 P L X}
    (h : Renames π a b) : Renames π (mapObs f a) (mapObs f b) := by
  refine ⟨?_, h.dead, h.infinite⟩
  rintro m x ⟨y, hy, rfl⟩
  exact ⟨π • y, h.exit m y hy, (Seg.smul_rmap _ _ π y).symm⟩

variable (E : Seg.NEnv 𝔸 P L)

theorem segmentHom_iff (a : Transition Fml X Y E) (b : Transition Fml X Z E)
    (f : Arrow 𝔸 Y Z) : SegmentHom E a b f ↔ ∀ y p,
      (b (f y)).1.1 p = mapObs (Head.map f) ((a y).1.1 p) := by
  constructor
  · intro h y p
    rw [h, segment_map]
  · intro h y
    exact Subtype.ext (Subtype.ext (funext fun p => (h y p).trans (segment_map _ _ _ p).symm))

private def segmentRule (K : Type u) : Rule (positions 𝔸 P L K) Fml X where
  holds {Y} _ o :=
    (∃ b : (Seg.segN 𝔸 E).T (Head 𝔸 Fml X Y), b.1.1 = o 1) ∧
    ∀ π : FinPerm 𝔸, (∀ a ∈ E.G, π a = a) → ∀ p : P, Renames π (o 1 p) (o π (π • p))
  image f o h := by
    obtain ⟨⟨b, hb⟩, hc⟩ := h
    refine ⟨⟨(Seg.segN 𝔸 E).bind b fun h => (Seg.segN 𝔸 E).ret (Head.map f h), ?_⟩,
      fun π ht p => renames_map (Head.map f) (hc π ht p)⟩
    exact funext fun p => (segment_map E _ b p).trans (congrArg _ (congrFun hb p))

private def system {K : Type u} (a : Transition Fml X Y E) (ha : Covariant E a)
    (hb : EndBound K E a) : System (segmentRule (Fml := Fml) (X := X) E K) where
  Y := Y
  next y := (a y).1.1
  bound := hb
  legal y := by
    refine ⟨⟨a ((1 : FinPerm 𝔸) • y), rfl⟩, fun π h p => ?_⟩
    change Renames π ((a ((1 : FinPerm 𝔸) • y)).1.1 p) ((a (π • y)).1.1 (π • p))
    rw [one_smul]
    exact ha π h y p

variable (Fml X)

/-- Finality among systems of bounded Krishnaswami segments. The structure
map and every input body take values in the original wait-fixed carrier. -/
theorem segment_final (K : Type u) :
    ∃ (Z : Type u) (_ : Nominal 𝔸 Z) (b : Transition Fml X Z E),
      Covariant E b ∧ EndBound K E b ∧
        ∀ (Y : Type u) [Nominal 𝔸 Y] (a : Transition Fml X Y E),
          Covariant E a → EndBound K E a → ∃! f : Arrow 𝔸 Y Z, SegmentHom E a b f := by
  obtain ⟨B, hB⟩ := exists_final (segmentRule (Fml := Fml) (X := X) E K)
  have ex (z : B.Y) : ∃ b : (Seg.segN 𝔸 E).T (Head 𝔸 Fml X B.Y), b.1.1 = B.next z := by
    obtain ⟨b, h⟩ := (B.legal z).1
    exact ⟨b, h.trans (congrArg B.next (one_smul _ z))⟩
  choose b hb using ex
  refine ⟨B.Y, B.names, b, ?_, ?_, ?_⟩
  · intro π h z p
    rw [hb, hb]
    have key := (B.legal z).2 π h p
    simp only [one_smul] at key
    exact key
  · intro z p
    rw [hb]
    exact B.bound z p
  · intro Y _ a ha hbound
    let A := system E a ha hbound
    have eq (f : Arrow 𝔸 Y B.Y) : SegmentHom E a b f ↔ Commutes A B f := by
      rw [segmentHom_iff]
      simp only [hb]
      exact ⟨fun h y => funext (h y), fun h y => congrFun (h y)⟩
    obtain ⟨f, hf, hu⟩ := hB A
    exact ⟨f, (eq f).mpr hf, fun g hg => hu g ((eq g).mp hg)⟩

end Silmaril.SSA.ResumptionModel.Proofs
