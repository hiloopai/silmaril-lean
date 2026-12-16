module

public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EffAlg.Thms
import Silmaril.SSA.Krishnaswami9BA.Std.Eff.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Effects

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.Guarded.Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Interpretation 𝔸 S W} (T : ThrModel I)

/-- Use Krishnaswami’s three predicates, assigning only nonblocking to
machine instructions. This builds a syntax algebra, not an effect
soundness claim. -/
theorem effects_exist : Nonempty (CEffAlg T) :=
  Proofs.SSA.MixedDerivations.effects_exist T

end Silmaril.SSA.MixedDerivations
