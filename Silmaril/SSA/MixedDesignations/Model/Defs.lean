module

public import Silmaril.SSA.KrishnaswamiDesignations.Compatibility.Thms

/-! Apply the released model equivalences at a fixed pair of
designations. The state algebra and the observation policy stay
together. See Neel Krishnaswami's ssa-v2, revision 311db28d. -/

@[expose] public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B W}

abbrev pack (I : Interpretation 𝔸 B W) : Guarded.Ref.Interpretation 𝔸 S W :=
  dsimp% [Guarded.Ref.Interpretation.indexEquiv] Guarded.Ref.Interpretation.indexEquiv.symm ⟨B, I⟩

abbrev packThreads (T : ThrModel I N) : Guarded.Ref.ThrModel (pack I) :=
  dsimp% [Guarded.Ref.ThrModel.indexEquiv] (Guarded.Ref.ThrModel.indexEquiv (pack I)).symm ⟨N, T⟩

variable {Γ : Ctx S} {T : ThrModel I N}

abbrev packAssn (P : Assn I Γ) : Guarded.Ref.Assn (pack I) Γ := ⟨P.sat, P.smul_mem⟩

abbrev packPart (P : CAssn T Γ) : Guarded.Ref.CAssn (packThreads T) Γ := ⟨P.sat, P.smul_mem⟩

abbrev packFormula (P : FmlIn T Γ) : Guarded.Ref.FmlIn (packThreads T) Γ :=
  ⟨P.at, P.at_smul, P.lv, P.lvl_at⟩

theorem pack_observable (I : Interpretation 𝔸 B W) : (pack I).Observable = I.Observable := rfl

end Silmaril.SSA.MixedDesignations
