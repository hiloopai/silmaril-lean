module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUpStd.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.ViewUpStd.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewUpStd.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type}

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The postcondition of the counterexample is not closed -/

/-- The postcondition of `not_rSafeD_view_mono_write`, "the view of the last entry of `l` is `0`
at `a`", is not closed under `Up`: it holds of the part with the entry `(1, v₀, 0)` at `l`, and
not of the part with the entry `(1, v₀, [a ↦ 1])`, which is above it at the view
`[l ↦ 1, a ↦ 1]`. -/
theorem lastVwPost_not_up {Fml : Type} [Nominal 𝔸 Fml] {l a : 𝔸} (hla : a ≠ l) (v₀ : Val 𝔸) :
    ¬ ∀ (D₁ D₂ : Finset 𝔸) (x : PUnit) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 (Mem 𝔸) Fml),
      D₁ ⊆ D₂ → (msgOrder 𝔸).Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ lastVwPost (Fml := Fml) l a D₁ →
      (x, V₂, q₂) ∈ lastVwPost (Fml := Fml) l a D₂ :=
  proof_lastVwPost_not_up hla v₀

end RAV

end SSA
