module

public import Silmaril.SSA.ThreadLaws.Commute.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.ThreadLaws.Commute.Pools

/-!
# Neel Krishnaswami's concurrent commute-local rule

New proofs of the derivation and its soundness at the pool model in *SSA v2*,
`notes/concurrent/equations.md` §4.12, `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `README.md` for assumptions and the later fork-first premise.
-/

public section

namespace Silmaril.SSA.ThreadLaws.Commute

open _root_.SSA Nom Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {A : S.Ty}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}
  {P Q : FmlIn T Γ} {D : CAssn T Γ} {U : CAssn T (A :: Γ)}
  {c : CTm T Γ (.arr .unit) .reg} {d : CTm T Γ (.arr A) .reg}
  {r : CTm T (A :: Γ) l .reg} {εc εd : 𝓔.E Γ} {εr : 𝓔.E (A :: Γ)} {φ ψ : Fx}

section Derivations

section Partial

variable (hlaw : CLaw.SubstClosed 𝓔 Ax) (hP : ∀ γ, Precise T.sem (P.at γ))
  (hc : CDer Sg 𝓔 Ax (.reg .part (.arr .unit Q.wk.assn φ) c P.assn εc))
  (hd : CDer Sg 𝓔 Ax (.reg .part (.arr A U ψ) d D εd))
  (hr : CDer Sg 𝓔 Ax (.reg .part L.wk r (Q.wk.assn.star U) εr))

include hlaw hP hc hd hr in
/-- Partial derivations of all four terms. Neither locality premise is needed to type them. -/
theorem typings_partial :
    CDer Sg 𝓔 Ax (.reg .part L (left c d r) (P.assn.star D) (𝓔.seq εc 𝓔.inhale)) ∧
    CDer Sg 𝓔 Ax (.reg .part L (early P Q c d r) (P.assn.star D)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq εd 𝓔.inhale)))) ∧
    CDer Sg 𝓔 Ax (.reg .part L (late P Q c d r) (P.assn.star D) (𝓔.seq εd 𝓔.inhale)) ∧
    CDer Sg 𝓔 Ax (.reg .part L (right c d r) (P.assn.star D) (𝓔.seq εd 𝓔.inhale)) :=
  Ref.ThreadLaws.Commute.typings_partial hlaw hP hc hd hr

end Partial

variable (hlaw : CLaw.SubstClosed 𝓔 Ax) (hP : ∀ γ, Precise T.sem (P.at γ))
  (hc : CDer Sg 𝓔 Ax (.reg .tot (.arr .unit Q.wk.assn φ) c P.assn εc))
  (hd : CDer Sg 𝓔 Ax (.reg .tot (.arr A U ψ) d D εd))
  (hr : CDer Sg 𝓔 Ax (.reg .part L.wk r (Q.wk.assn.star U) εr))

include hlaw hP hc hd hr in
/-- Apply `typings_partial` to the total typings used in the derivation. -/
theorem typings :
    CDer Sg 𝓔 Ax (.reg .part L (left c d r) (P.assn.star D) (𝓔.seq εc 𝓔.inhale)) ∧
    CDer Sg 𝓔 Ax (.reg .part L (early P Q c d r) (P.assn.star D)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq εd 𝓔.inhale)))) ∧
    CDer Sg 𝓔 Ax (.reg .part L (late P Q c d r) (P.assn.star D) (𝓔.seq εd 𝓔.inhale)) ∧
    CDer Sg 𝓔 Ax (.reg .part L (right c d r) (P.assn.star D) (𝓔.seq εd 𝓔.inhale)) :=
  typings_partial hlaw hP (.forgetReg hc) (.forgetReg hd) hr

include hlaw hP hc hd hr in
/-- The pinned outer equation. Only the two prefix regions need total typings and locality. -/
theorem derive (hlc : c.Local) (hld : d.Local) :
    CDer Sg 𝓔 Ax (.eqReg true L (left c d r) (right c d r) (P.assn.star D)) :=
  Ref.ThreadLaws.Commute.derive hlaw hP hc hd hr hlc hld

include hlaw hP hc hd in
/-- Carry the untouched frame of §4.12 through `d` to the continuation. -/
theorem derive_framed (F : CAssn T Γ)
    (hk : CDer Sg 𝓔 Ax (.reg .part L.wk r (Q.wk.assn.star (U.star F.wk)) εr))
    (hlc : c.Local) (hld : d.Local) :
    CDer Sg 𝓔 Ax (.eqReg true L (left c d r) (right c d r) (P.assn.star (D.star F))) :=
  derive hlaw hP hc (.frameReg .tot hd F) hk hlc hld

end Derivations

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

/-- Fork-first needs a totally valid local child. The parent prefix may diverge. -/
theorem first (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidRegT (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidReg (.arr A U ψ) d D)
    (hr : CValidReg L.wk r (Q.wk.assn.star U)) (hlc : c.Local) :
    CEqReg (EqSem.pool T hE hI hW hL) L (early P Q c d r) (left c d r) (P.assn.star D) :=
  Ref.ThreadLaws.Commute.first hE hI hW hL hP hc hd hr hlc

/-- Fork-past needs a totally valid local parent prefix. The child may diverge. -/
theorem past (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidReg (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidRegT (.arr A U ψ) d D)
    (hr : CValidReg L.wk r (Q.wk.assn.star U)) (hld : d.Local) :
    CEqReg (EqSem.pool T hE hI hW hL) L (early P Q c d r) (late P Q c d r) (P.assn.star D) :=
  Ref.ThreadLaws.Commute.past hE hI hW hL hP hc hd hr hld

/-- Fork-join under the result binder of `d`. Both regions may diverge. -/
theorem finish (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidReg (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidReg (.arr A U ψ) d D)
    (hr : CValidReg L.wk r (Q.wk.assn.star U)) :
    CEqReg (EqSem.pool T hE hI hW hL) L (late P Q c d r) (right c d r) (P.assn.star D) :=
  Ref.ThreadLaws.Commute.finish hE hI hW hL hP hc hd hr

/-- Both serial orders are partially valid and equivalent for all pool observations.
Total validity suffices without a derivation, an effect algebra or law satisfaction. -/
theorem pools (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidRegT (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidRegT (.arr A U ψ) d D)
    (hr : CValidReg L.wk r (Q.wk.assn.star U)) (hlc : c.Local) (hld : d.Local) :
    CEqReg (EqSem.pool T hE hI hW hL) L (left c d r) (right c d r) (P.assn.star D) :=
  Ref.ThreadLaws.Commute.pools hE hI hW hL hP hc hd hr hlc hld

/-- The pool theorem with an explicit, arbitrary frame. -/
theorem pools_framed (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidRegT (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidRegT (.arr A U ψ) d D) (F : CAssn T Γ)
    (hr : CValidReg L.wk r (Q.wk.assn.star (U.star F.wk))) (hlc : c.Local) (hld : d.Local) :
    CEqReg (EqSem.pool T hE hI hW hL) L (left c d r) (right c d r) (P.assn.star (D.star F)) :=
  pools hE hI hW hL hP hc (hd.frame hW F) hr hlc hld

end Silmaril.SSA.ThreadLaws.Commute
