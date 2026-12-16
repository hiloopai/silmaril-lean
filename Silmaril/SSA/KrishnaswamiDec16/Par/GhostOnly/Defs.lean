module

public import Silmaril.SSA.Krishnaswami.Par.GhostOnly.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostOnly.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

variable (𝔸 S₀ El W) in
/-- The steps of typed terms: an action of `M₀`, and `observe` of a functional family. -/
def TStepD16 : (ghostSig 𝔸 S₀ El W).Act → Prop
  | ⟨.inl _, _⟩ => True
  | ⟨.inr (.observe s), 𝓟⟩ => Fam.Functional (𝓟 : Fam 𝔸 (El s) W)
  | ⟨.inr (.inhale _), _⟩ => False
  | ⟨.inr (.exhale _), _⟩ => False
  | ⟨.inr .new, _⟩ => False

variable (El M₀) in
/-- A step of a typed term that is local: a local action of `M₀`, or `observe` of a functional
family. -/
def TLocal (a : (ghostSig 𝔸 S₀ El W).Act) : Prop := GLocal El M₀ a ∧ TStepD16 𝔸 S₀ El W a

variable (El) in
/-- The machine with the ghost steps of typed terms: any other ghost step faults. -/
noncomputable def withGhostTD16 (M₀ : Machine 𝔸 S₀ W) : Machine 𝔸 (ghostSig 𝔸 S₀ El W) W :=
  (M₀.withGhost El).only (TStepD16 𝔸 S₀ El W)

end Machine

end SSA
