module

public import Silmaril.SSA.MixedSCBounds.Pool.Thms

/-! The upper comparison keeps every binder literally. The invariant
can depend on the scheduler, for instance on which CAS is next. -/

@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- Projection of successful runs only. No converse for faults is implied. -/
structure Projection (N : Machine 𝔸 (S.withView 𝔸) (Mem 𝔸)) (M : Machine 𝔸 S W)
    (ρ : Mem 𝔸 → W) (P : St 𝔸 S X × Views 𝔸 → Mem 𝔸 → Prop) : Prop where
  step : ∀ {c m B d n}, P c m → RPoolStep N c m B d n →
    M.PoolStep c.1 (ρ m) B d.1 (ρ n) ∧ P d n

end Silmaril.SSA.MixedSCBounds
