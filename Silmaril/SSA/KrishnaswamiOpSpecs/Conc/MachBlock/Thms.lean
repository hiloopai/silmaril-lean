module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Run.Support.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Conc.MachBlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MachBlock.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
/-- **(I0) for the machine with the ghost steps of typed terms.**  If no action of `M₀` blocks, none of
`M₀.withGhostTD16 El` does. -/
theorem withGhostT_not_blocked (h : ∀ (a : S₀.Act) (w : W), M₀.step a w ≠ some ∅)
    (a : (ghostSig 𝔸 S₀ El W).Act) (w : W) : (M₀.withGhostTD16 El).step a w ≠ some ∅ :=
  proof_withGhostT_not_blocked h a w

end SSA.Machine

namespace SSA.Designated

open Nom SepAlg
open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

namespace Model

variable {I : Model 𝔸 𝒟 W}

/-- **(I0) for the machine of threads**: no action of it blocks, if none of the model does. -/
theorem mt_not_blocked (h : ∀ a w, I.mach.step a w ≠ some ∅)
    (a : I.sig.Act) (w : W) : I.Mt.step a w ≠ some ∅ :=
  Machine.withGhostT_not_blocked h a w

end Model

end Ref

end SSA.Designated
