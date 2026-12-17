module

public import Silmaril.SSA.SignatureRestriction.RA.Step.Thms

/-! Compare the actual RA runs, with private names bound as in the postcondition. -/

@[expose] public section

namespace SSA.SignatureRestriction.Viewed

open Nom RAV

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]

/-- The bound result of an exit, including the final view used by `RPoolTripleV`. -/
def ExitsTo (L : Machine 𝔸 (S.withView 𝔸) W) (c : St 𝔸 S X × Views 𝔸) (m : W)
    (o : Res 𝔸 (X × RA.View 𝔸 × W)) : Prop :=
  ∃ B x V w, RPoolExitsV L c m B x V w ∧ o = Res.mk B (x, V, w)

/-- Comparison before masking by faults or forgetting the main thread's final view. -/
structure Agrees (L : Machine 𝔸 (S.withView 𝔸) W) (M : Machine 𝔸 (U.withView 𝔸) W)
    (σ : St 𝔸 S X) (τ : St 𝔸 U X) : Prop where
  exits : ∀ v w o, ExitsTo L (σ, v) w o ↔ ExitsTo M (τ, v) w o
  faults : ∀ v w, RPoolFaults L (σ, v) w ↔ RPoolFaults M (τ, v) w
  diverges : ∀ v w, RPoolDiverges L (σ, v) w ↔ RPoolDiverges M (τ, v) w
  deadlocks : ∀ v w, RPoolDeadlocks9BA L (σ, v) w ↔ RPoolDeadlocks9BA M (τ, v) w

end SSA.SignatureRestriction.Viewed
