module

public import Silmaril.SSA.MixedDerivations.Relation.Defs
public import Silmaril.SSA.MixedDerivations.Pull.Thms
public import Silmaril.SSA.MixedDerivations.Frame.Thms
public import Silmaril.SSA.MixedSafety.Stage.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.ClausesNames.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Relation

public section
namespace Silmaril.SSA.MixedDerivations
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

theorem knMono : (relation T f app).KnMono := fun h hk => Known.grow hk h

theorem ret : (relation T f app).Ret := fun hx hk hp => held_ret hx hk hp

theorem cons : (relation T f app).Cons := fun h hc => held_conseq h hc

theorem seq : (relation T f app).Seq := fun hd _ hs hk hc h =>
  held_bind (clauses_names T f app) hd hs hk hc fun x U q t D' => h x (U, (q, t)) D'

theorem frame (hb : f.RetBij) : (relation T f app).Frame := fun h hp hk =>
  held_frame (machine_grows f hb) (fun q t => h (_, (q, t))) hp hk

theorem loop : (relation T f app).Loop := fun hd _ _ hs h hx hk hp =>
  held_loop (clauses_names T f app) hd hs (fun x U q t D' => h x (U, (q, t)) D') hx hk hp

/-- The only control rule using equivariance of family application. -/
theorem forget (ha : AppEquiv T app) : (relation T f app).Forget :=
  Proofs.SSA.MixedDerivations.forget T f app ha

end Silmaril.SSA.MixedDerivations
