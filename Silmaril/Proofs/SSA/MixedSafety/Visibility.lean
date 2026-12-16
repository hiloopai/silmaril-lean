module

public import Silmaril.SSA.MixedSafety.Visibility.Defs
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety

open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 H C Y : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 H] [NomSepAlg 𝔸 C] [Nominal 𝔸 Y]

omit [Infinite 𝔸] in
theorem noCell_smul {P : Fam 𝔸 Y (H × C)} (hp : NoCell P) (π : FinPerm 𝔸) :
    NoCell (π • P) := by
  intro b h c hm
  have hh := (Fam.mem_smul_sat (π := π⁻¹)).mpr hm
  rw [inv_smul_smul] at hh
  have he := (Fam.mem_smul_sat (π := π)).mpr (hp (π⁻¹ • b) (π⁻¹ • h) (π⁻¹ • c) hh)
  simpa only [Prod.smul_mk, smul_inv_smul, NomSepAlg.smul_emp] using he

variable {S : ActSig.{0}} {I : Type} {El : I → Type} [∀ i, Nominal 𝔸 (El i)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {M₀ : Machine 𝔸 S H} {i : I}
  {P : Fam 𝔸 (El i) H} {h : H}

theorem observe_enabled :
    (M₀.withGhostTD16 El).step ⟨.inr (.observe i), P⟩ h ≠ none ↔
      P.Functional ∧ ∃ b, Reads P h b := by
  let a : (ghostSig 𝔸 S El H).Act := ⟨.inr (.observe i), P⟩
  by_cases hf : P.Functional
  · have e := Machine.only_step_of (M := M₀.withGhost El)
      (𝒜 := Machine.TStepD16 𝔸 S El H) (a := a) hf h
    change (M₀.withGhostTD16 El).step ⟨.inr (.observe i), P⟩ h = orFault (observeSet P h) at e
    rw [e]
    have he : orFault (observeSet P h) ≠ none ↔ (observeSet P h).Nonempty := by
      simp [orFault, Set.nonempty_iff_ne_empty]
    refine he.trans ?_
    exact ⟨fun ⟨_, b, r, p, hj, hp, _⟩ => ⟨hf, b, r, p, hj, hp⟩,
      fun ⟨_, b, r, p, hj, hp⟩ => ⟨_, b, r, p, hj, hp, rfl⟩⟩
  · have e := Machine.only_step_not (M := M₀.withGhost El)
      (𝒜 := Machine.TStepD16 𝔸 S El H) (a := a) hf h
    exact ⟨fun h => (h e).elim, fun h => (hf h.1).elim⟩

end Silmaril.Proofs.SSA.MixedSafety
