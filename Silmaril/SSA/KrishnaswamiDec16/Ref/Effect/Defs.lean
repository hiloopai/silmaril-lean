module

public import Silmaril.SSA.Krishnaswami.Ref.Effect.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.GhostComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Effect.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

/-- The choice between two regions, by a ghost: `let b = inhale (b : 1 + 1. emp); case b {…}`. -/
abbrev RTmD16.choice (r r' : RTmD16 I Γ l .reg) : RTmD16 I Γ l .reg :=
  .inhale (.sum .unit .unit) AssnD16.emp (.case (.var .z) r.wk.wk r'.wk.wk)

theorem RTmD16.den_case_of_inl {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)} {γ : I.env Γ}
    {a : I.ty A} (hv : I.val v γ = Sum.inl a) (r₁ : RTmD16 I (A :: Γ) l .reg)
    (r₂ : RTmD16 I (B :: Γ) l .reg) : (RTmD16.case v r₁ r₂).den γ = r₁.den (γ, a) := by
  simp only [RTmD16.den, hv]

end Ref

end SSA
