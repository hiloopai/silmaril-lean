module

public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Thread.PoolLawGoals.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/UnitPred.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his theorem statements and proofs to the versioned imports. -/

public section

namespace SSA.V2cf150ea.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- Each satisfied law between two valid terms preserves the unit predicates in both directions. -/
theorem CLaw.unit_iffS {Es : EffSem I} {𝓔 : Vff77e904.Ref.CEffAlg T} {Ax : CAx T} {b : Bool}
    (hSat : Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL) Es 𝓔 Ax b)
    (hl : Vff77e904.Ref.CLaw 𝓔 Ax (fun j => j.ValidSeg Es) b L r r' P) (hv : CValidReg L r P)
    (hv' : CValidReg L r' P) (π : Pred) : CUnitReg π r P ↔ CUnitReg π r' P :=
  Designated.SC.CEqReg.unit_iff hE hI hW1 hL (hSat hl hv hv') π

include hE hI hW1 hL in
/-- Running the local, totally typed child first preserves the unit predicate of the whole region. -/
theorem unit_forkFirst {Es : EffSem I} {𝓔 : Vff77e904.Ref.CEffAlg T} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (Vff77e904.Ref.CJudg.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).ValidSeg Es)
    (hv : CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) (π : Pred) :
    CUnitReg π (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
        P₀ ↔
      CUnitReg π (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  Designated.SC.PoolEqAt.unit_iff hv hv'
    (Vff77e904.Ref.poolLawS_forkFirst hE hI hW1 hL P Q d r hc hΦ hent hct hv hv') π

end SSA.V2cf150ea.Ref
