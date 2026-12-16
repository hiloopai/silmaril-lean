module

public import Silmaril.SSA.RecordDerivations.Defs
public import Silmaril.SSA.BasePreservation.Abstraction.Thms

/-! # Testing the pointwise proof at a single stoup let in Neel Krishnaswami's SSA -/

@[expose] public section
namespace SSA.RecordDerivations
open SSA.Std Ref BaseStructure BasePreservation Escape Abstraction RecordSaturation

/-- The outer label inferences used to suspend a region equation behind a unit handler. -/
def Suspend (b : Rule) : Prop := b = .congSletLab ∨ b = .congLam ∨ b = .reflLab

/-- Test the pointwise relation only on suspended regions ignoring a location
argument. Both weakened region typings are supplied. The region comparison
may use fully permissive exits. Syntactically identical handlers pass directly. -/
def PointwiseDelay (N : Type) [DecidableEq N] [Infinite N] : Prop :=
  ∀ {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
    {r s : RTm (model N) Γ l .reg},
    Outer Suspend (.eqLab L (delay Addr r) (delay Addr s) (.arr Addr P.wk .none)) →
    Proven (.reg .part (L.wk (A := Addr)) r.wk P.wk Fx.none) →
    Proven (.reg .part (L.wk (A := Addr)) s.wk P.wk Fx.none) →
    delay Addr r = delay Addr s ∨
      Proven (.eqReg (exits (model N) (Addr :: Γ) l)
        (.app (delay Addr r).wk (.var .z)) (.app (delay Addr s).wk (.var .z)) P.wk)

end SSA.RecordDerivations
