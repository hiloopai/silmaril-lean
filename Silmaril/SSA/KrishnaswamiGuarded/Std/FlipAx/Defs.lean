module

public import Silmaril.SSA.Krishnaswami9BA.Std.FlipAx.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/FlipAx.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open SC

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

end SSA.Guarded
