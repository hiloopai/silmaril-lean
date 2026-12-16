module

public import Silmaril.SSA.MixedDerivations.Relation.Defs
public import Silmaril.SSA.MixedDerivations.Resources.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeNodes.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Transfer

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

/-- Join takes the child's post at its own publishing view. -/
theorem joinThread : (relation T f app).Join :=
  Proofs.SSA.MixedDerivations.joinThread T f app

theorem detach : (relation T f app).Detach :=
  Proofs.SSA.MixedDerivations.detach T f app

theorem destroy : (relation T f app).Destroy :=
  Proofs.SSA.MixedDerivations.destroy T f app

theorem newlock {tot : Prop} : (relation T f app).Newlock tot :=
  Proofs.SSA.MixedDerivations.newlock T f app

/-- Fork preserves the parent's frame and obligation. The child's
ordinary return is redirected to the stop post for its handle. -/
theorem fork : (relation T f app).Fork :=
  Proofs.SSA.MixedDerivations.fork T f app

end Silmaril.SSA.MixedDerivations
