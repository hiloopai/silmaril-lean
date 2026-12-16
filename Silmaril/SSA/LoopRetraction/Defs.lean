module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms

/-!
# Loop simulation with a pure map back

Silmaril proofs of the argument in Neel Krishnaswami’s *ssa-v2*,
`notes/concurrent/ghost.md`, case (b), at
`160b170496130716d9d78849209f18feb0a1a2ce`.
-/

public section

namespace SSA.LoopRetraction

open Designated SepAlg
open Designated.Ref hiding CDerOn
open scoped ProdAlg
open Lockset.Ref (CDerOn)
open Specified.Ref (OpSpecs)
open SSA.Ref (CRuleD16)

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- Rules used to compose two label equations around the uniformity step.
Typing is always at flag false. The equation flag is chosen by the caller. -/
structure Steps (R : Bool → CRuleD16 → Prop) (b : Bool) : Prop where
  fix : R false .fix
  stoup : R false .stoup
  slet : R false .sletLab
  refl : R b .reflLab
  symm : R b .symmLab
  trans : R b .transLab
  cong : R b .congSletLab
  beta : R b .stoupBetaLab

/-- Ordinary partial typings used by stoup β. Read `h.ssubst π` as
“enter by `h`, then run `π`”. No restriction on how these typings were derived. -/
structure Composites {I : Interpretation A B W} {T : ThrModel I N}
    (Sg : OpSpecs T) (E : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop)
    (L : LTyR T.parts Γ l) (M : LTyR T.parts Γ m) (M' : LTyR T.parts Γ m')
    (h : CTm T Γ ξ m' (.lab m)) (π : CTm T Γ ξ m (.lab m'))
    (x : CTm T Γ ξ l (.lab m)) (y : CTm T Γ ξ l (.lab m')) : Prop where
  back : CDerOn Sg E Ax R (.lab .part M (h.ssubst π) M)
  projected : CDerOn Sg E Ax R (.lab .part L (π.ssubst x) M')
  target : CDerOn Sg E Ax R (.lab .part L (h.ssubst y) M)

end SSA.LoopRetraction
