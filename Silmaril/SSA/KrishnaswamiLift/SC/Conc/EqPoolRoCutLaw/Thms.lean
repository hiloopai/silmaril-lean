module

public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRoCutLaw.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EqPoolRoCutLaw.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his theorem statements and proofs to the versioned imports. -/

public section

namespace SSA.V2cf150ea.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {𝓔 : Vff77e904.Ref.CEffAlg T}

/-- The four-clause pool equality satisfies the inner laws if it respects the given axioms. -/
theorem sat_ofPoolS_inner {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → Designated.SC.PoolEqAt s s' P) :
    Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
  (Vff77e904.Ref.sat_ofPoolS_iff hE hI hW1 hL (poolDaggerLe T hE hI hW1 hL)).2
    (fun hl hv hv' => Vff77e904.Ref.hIn_ofPoolS hE hI hW1 hL hAx hl hv hv')

end SSA.V2cf150ea.Ref
