module

public import Silmaril.SSA.MixedDerivations.Relation.Defs
public import Silmaril.SSA.MixedSafety.Typed.Thms
public import Silmaril.SSA.MixedSafety.Machine.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Observe

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Ref.ModelD16 𝔸 S (State 𝔸 F)} (T : Ref.ThrModelD16 I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

/-- Functional visible families suffice for the typed rule, even
when the assertion frame owns protocol cells. -/
theorem observe : ObserveWhen (relation T f app) (fun _ P => Visible P) :=
  Proofs.SSA.MixedDerivations.observe T f app

end Silmaril.SSA.MixedDerivations
