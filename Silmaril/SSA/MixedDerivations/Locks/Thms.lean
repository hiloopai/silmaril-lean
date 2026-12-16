module

public import Silmaril.SSA.MixedDerivations.Relation.Defs
public import Silmaril.SSA.MixedDerivations.Resources.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeNodes.Thms
import Silmaril.SSA.AssertionPowerset.Refinement.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Locks

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

/-- Receive the invariant at the publishing view. The held bit and
the obligation set change together. -/
theorem acquire {tot : Prop} : (relation T f app).Acquire tot :=
  Proofs.SSA.MixedDerivations.acquire T f app

/-- Publish precisely the invariant at the releasing view and keep
the residual frame. -/
theorem release {tot : Prop} : (relation T f app).Release tot :=
  Proofs.SSA.MixedDerivations.release T f app

end Silmaril.SSA.MixedDerivations
