module

public import Silmaril.SSA.MixedDesignations.Contracts.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyNode.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.SafetyNode.Thms

/-! Reuse the tree and the holding without translating either. -/

@[expose] public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B W} {T : ThrModel I N}

abbrev indexed (T : ThrModel I N) (R : Guarded.Ref.SafeRel (packThreads T)) : SafeRel T :=
  ⟨R.Rs, R.er, R.Kn, @R.safe⟩

end Silmaril.SSA.MixedDesignations
