module

public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.ResourceLaws.Write.Thms
import Silmaril.Proofs.SSA.LawsAudit.Recovery.Thms

/-!
# Deriving heap equations from ghost equations

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§4.8. See `NOTICES/KrishnaswamiSSA`. Adapted from Silmaril's
`RuleCorrespondence.Recovery` for the base calculus. The region law table is
a parameter so the two derived laws need not be generators.
-/

public section

namespace SSA.LawsAudit.Recovery

open Ref Nom SepAlg SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸)
local notation "LocT" => Ty.base SBase.loc
local notation "ValT" => Ty.base SBase.val

variable {Ax : CAx (thr 𝔸)} {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ LocT} {v : Tm sig .pure Γ ValT} {b : Bool}
  {r : CTm (thr 𝔸) Γ k .reg} {ε δ φ : Fx}

/-- Read a known value using one read/observe instance and the ghost
observation law. The three partial typings may have different grades. -/
theorem read_via_observe {s : CTm T (ValT :: Γ) k .reg}
    (inst : Ax L (.op SEOp.read l s) (.observe ValT (pt l.wk (.var .z)) s) F)
    (owned : F.Entails ((liftA T (pt l v)).star .top))
    (hd : D Ax (.reg .part L (.op SEOp.read l s) F ε))
    (ho : D Ax (.reg .part L (.observe ValT (pt l.wk (.var .z)) s) F δ))
    (hc : D Ax (.reg .part L (s.subst₁ v) F φ)) :
    D Ax (.eqReg b L (.op SEOp.read l s) (s.subst₁ v) F) :=
  Proofs.read_via_observe inst owned hd ho hc

/-- Cancel an allocation and immediate free from one partial suffix typing.
Two instances of the signature suffice, with substitution closure for
weakening. The suffix may contain arbitrary thread operations. -/
theorem alloc_free_via_new (cl : CLaw.SubstClosed (eff 𝔸) Ax)
    (v : Tm sig .pure Γ ValT) (hr : D Ax (.reg .part L r F ε))
    (free : Ax L.wk (.op SEOp.free (.var .z) r.wk.wk)
      (.exhale .unit (ptAny (.var .z)).wk r.wk.wk)
      ((liftA T (ptAny (.var .z))).star (F.wk (A := LocT))))
    (alloc : let U : Assn (model 𝔸) (LocT :: Γ) := pt (.var .z) v.wk
      let a := CTm.exhale .unit U.wk r.wk.wk
      Ax L (.op SEOp.alloc v a) (.new (.inhale .unit U.wk a.wk)) F) :
    D Ax (.eqReg b L (.op SEOp.alloc v (.op SEOp.free (.var .z) r.wk.wk)) r F) :=
  Proofs.alloc_free_via_new cl v hr free alloc

end SSA.LawsAudit.Recovery
