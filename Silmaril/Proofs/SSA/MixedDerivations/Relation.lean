module

public import Silmaril.SSA.MixedDerivations.Relation.Defs
public import Silmaril.SSA.MixedDerivations.Pull.Thms
public import Silmaril.SSA.MixedDerivations.Frame.Thms
public import Silmaril.SSA.MixedSafety.Stage.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.ClausesNames.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

theorem machine_grows (hb : f.RetBij) : ViewGrows (machine f) :=
  restrict_grows _ (ghostMap_retBij hb) (viewGrows _ _ _ _ state_w1 Atomic.viewGrowsC)

theorem clauses_names : (clauses T f app).Names :=
  pull_names _ (ghostFamily_names _ _ Atomic.atFam_names)

/-- The only control rule using equivariance of family application. -/
theorem forget (ha : AppEquiv T app) : (relation T f app).Forget := by
  intro l A D s c ρ hA hc hd hk hs
  have hm := meaning_perm T.sem_smul
  exact held_forget (Machine.restrict_equivariant (parts_equivariant I.ty) _)
    (pull_equiv _ (ghostFamily_equiv _ _ (Atomic.atFam_equiv hm ha)))
    (pull_forget _ (ghostFamily_forget _ _ (Atomic.atFam_forget hm ha))) hm hA hc hd hk hs

end Silmaril.Proofs.SSA.MixedDerivations
