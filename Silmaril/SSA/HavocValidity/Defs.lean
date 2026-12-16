module

public import Silmaril.SSA.HavocDerivations.Response.Thms
public import Silmaril.SSA.ContextsComparison.Motion.Thms

/-!
# Validity of the concurrent action and havoc rules

Neel Krishnaswami's *ssa-v2*, concurrent equations §4.8 and theorem L1.
See `NOTICES/KrishnaswamiSSA` for the source pin.
-/

@[expose] public section

namespace SSA.HavocValidity

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

/-- Compare a placement of havoc with a single havoc after the action.
Quantify over all precise predicates, inputs entailing the split and
threaded tails. Only the two whole regions need to be valid. The action
kind is unrestricted here so that the necessity of the guard can be tested. -/
def ValidPlacement (A : Type) [DecidableEq A] [Infinite A] (f : SEOp) (p : Placement) : Prop :=
  ∀ {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr A).parts Γ k}
    {Q : Assn (model A) Γ} {P : CAssn (thr A) Γ} {v : Tm sig .pure Γ (sig.esrc f)}
    (e : Tm sig .pure Γ ((specs A).sp f).G) (r : CTm (thr A) (sig.etrg f :: Γ) k .reg),
    (∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) →
    P.Entails ((liftA (thr A) (Q.star (((specs A).sp f).preAt v e))).star .top) →
    let s := p.region Q f v r
    let t := Placement.after.region Q f v r
    CValidReg L s P → CValidReg L t P → TEqAt L s t P ∧ PoolEqAt s t P

end SSA.HavocValidity
