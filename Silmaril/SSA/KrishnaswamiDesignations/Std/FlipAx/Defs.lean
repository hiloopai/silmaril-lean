module

public import Silmaril.SSA.Krishnaswami9BA.Std.FlipAx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/FlipAx.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

variable (𝔸) in
/-- `flip` in the machine of threads of the standard model. -/
noncomputable abbrev flipS : (model 𝔸).Mt.Sched := (model 𝔸).flipS

/-- `r[b̄/b]`, for `b` the newest variable of `r`. -/
noncomputable def flipSwap (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) :
    CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg :=
  r.substTop flipNot

end SC.Std

end SSA.Designated
