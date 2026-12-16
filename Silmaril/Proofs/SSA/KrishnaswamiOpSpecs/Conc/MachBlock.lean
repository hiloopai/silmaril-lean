module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Run.Support.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MachBlock.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem proof_withGhostT_not_blocked (h : ∀ (a : S₀.Act) (w : W), M₀.step a w ≠ some ∅)
    (a : (ghostSig 𝔸 S₀ El W).Act) (w : W) : (M₀.withGhostTD16 El).step a w ≠ some ∅ := by
  by_cases ht : TStepD16 𝔸 S₀ El W a
  · rw [show (M₀.withGhostTD16 El).step a w = (M₀.withGhost El).step a w from only_step_of ht w]
    obtain ⟨k, v⟩ := a
    rcases k with k | (s | s | s | _)
    · exact h ⟨k, v⟩ w
    · exact ht.elim
    · exact ht.elim
    · show orFault (observeSet (A := El s) v w) ≠ some ∅
      unfold orFault
      split_ifs with he
      · exact (Option.some_ne_none _).symm
      · exact fun e => he (Option.some.inj e)
    · exact ht.elim
  · rw [show (M₀.withGhostTD16 El).step a w = none from only_step_not ht w]
    exact (Option.some_ne_none _).symm

end SSA.Machine

namespace SSA.Designated

open Nom SepAlg
open scoped Pointwise

end SSA.Designated
