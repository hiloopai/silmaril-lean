module

public import Silmaril.SSA.LoopRetraction.Defs
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaThen.Thms

/-! # Effect annotations for pure projections
See Neel Krishnaswami's *ssa-v2*, equations §4.1 and the loop retraction
in `notes/concurrent/ghost.md` at `aec6fb55`. -/

@[expose] public section

namespace SSA.LoopRetraction

open Designated Designated.Ref SepAlg
open scoped ProdAlg
variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

/-- Rules for retyping a pure projection. Both law tables agree on these. -/
def PureRules (_ : Bool) : SSA.Ref.CRuleD16 → Prop
  | .stoup | .fst | .snd | .pair | .top | .lam | .app | .let_ | .letpair | .case
  | .exLab | .abort | .sletReg | .sletLab | .conseq | .subLab | .subEffectReg => True
  | _ => False

variable {Γ : Ctx S} {ξ : Comp Γ} {l k m n : S.LTy} {E : CEffAlg T}

/-- Equations §4.1 leaves the effects of label typings implicit.
The assertions at both interfaces must be unchanged. -/
def Endpoint (D : CJudg T E → Prop) (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∃ L' M', L'.set Fx.none = L.set Fx.none ∧ M'.set Fx.none = M.set Fx.none ∧
    D (.lab .part L' t M')

/-- A literal equation with the two presupposed typings. -/
structure TypedEq (D : CJudg T E → Prop) (b : Bool) (L : LTyR T.parts Γ l)
    (t u : CTm T Γ ξ l (.lab k)) (M : LTyR T.parts Γ k) : Prop where
  left : Endpoint D L t M
  right : Endpoint D L u M
  eq : D (.eqLab b L t u M)

/-- The premises of loop simulation (b), with the implicit exit typing.
Only the equation of the single round is used, so its endpoint typings
can be omitted even if the chosen rules do not enforce them. -/
structure MapBack (D : CJudg T E → Prop) (b : Bool)
    (L : LTyR T.parts Γ l) (K : LTyR T.parts Γ k) (M : LTyR T.parts Γ m) (M' : LTyR T.parts Γ n)
    (s : CTm T Γ ξ l (.lab k)) (t : CTm T Γ ξ (.prod k m) (.lab m))
    (u : CTm T Γ ξ (.prod k n) (.lab n))
    (h : CTm T Γ ξ n (.lab m)) (π : CTm T Γ ξ m (.lab n)) : Prop where
  exit : Endpoint D L s K
  old : Endpoint D (.prod K M) t M
  new : Endpoint D (.prod K M') u M'
  enter : Endpoint D M' h M
  project : Endpoint D M π M'
  pure : π.Pure
  back : TypedEq D b M (h.ssubst π) .stoup M
  round : D (.eqLab b (.prod K M)
    (u.ssubst (.pair (.fst .stoup) (π.ssubst (.snd .stoup)))) (π.ssubst t) M')

end SSA.LoopRetraction
