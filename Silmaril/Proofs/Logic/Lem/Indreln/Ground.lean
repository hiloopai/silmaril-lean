module

public import Silmaril.Logic.Lem.Indreln.Ground.Defs
public import Silmaril.Logic.Lem.Indreln.Thms
public import Silmaril.Semantics.SOS.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Proofs

open Core Silmaril.Semantics

variable {T : TypeModel} {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  (M : Model F) (δ : TyEnv n)

theorem supports_iff (p : Premise F σ Γ) (ρ : Env δ Γ) (X : Relations T σ δ) :
    p.holds M δ X ρ ↔ ∃ js, p.supports M δ ρ js ∧ ∀ j ∈ js, j.holds X := by
  induction p with
  | test _ | call _ => simp [Premise.holds, Premise.supports]
  | both p q hl hr =>
      simp only [Premise.holds, Premise.supports, hl, hr]
      constructor
      · rintro ⟨⟨ls, hl, hls⟩, ⟨rs, hr, hrs⟩⟩
        exact ⟨ls ++ rs, ⟨ls, rs, hl, hr, rfl⟩, List.forall_mem_append.mpr ⟨hls, hrs⟩⟩
      · rintro ⟨_, ⟨ls, rs, hl, hr, rfl⟩, h⟩
        obtain ⟨hls, hrs⟩ := List.forall_mem_append.mp h
        exact ⟨⟨ls, hl, hls⟩, ⟨rs, hr, hrs⟩⟩
  | either _ _ hl hr =>
      simp only [Premise.holds, Premise.supports, hl, hr, or_and_right, exists_or]

variable (B : Block F σ)

theorem immediate_iff (X : Relations T σ δ) (j : Fact T σ δ) :
    SOS.immediate (B.ground M δ) (fun a => a.holds X) j ↔
      j.holds (consequences M δ B.ruleSet X) := by
  constructor
  · rintro ⟨g, ⟨r, hr, ρ, hs, he⟩, hj, hp⟩
    exact ⟨r, hr, ρ, (supports_iff M δ r.premise ρ X).mpr ⟨_, hs, hp⟩, he.trans hj⟩
  · rintro ⟨r, hr, ρ, hp, he⟩
    obtain ⟨js, hs, hjs⟩ := (supports_iff M δ r.premise ρ X).mp hp
    exact ⟨⟨js, j⟩, ⟨r, hr, ρ, hs, he⟩, rfl, hjs⟩

theorem derives_iff (j : Fact T σ δ) :
    SOS.Derives (B.ground M δ) j ↔ j.holds (B.denotes M δ) := by
  let R := B.ground M δ
  let X : Relations T σ δ := fun i => {xs | SOS.Derives R ⟨i, xs⟩}
  have hx : consequences M δ B.ruleSet X ≤ X := by
    intro i xs h
    have step : SOS.immediate R (SOS.Derives R) ⟨i, xs⟩ :=
      (immediate_iff M δ B X ⟨i, xs⟩).mpr h
    rwa [SOS.immediate_derives] at step
  constructor
  · apply SOS.derives_le_of_immediate_le (R := R) (M := fun a => a.holds (B.denotes M δ)) _ j
    intro a h
    rw [← B.unfold M δ]
    exact (immediate_iff M δ B _ a).mp h
  · exact fun h => B.induction M δ ((prefixed_iff M δ B.ruleSet X).mp hx) j.1 h

end Silmaril.Logic.Lem.Indreln.Proofs
