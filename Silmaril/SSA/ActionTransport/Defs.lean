module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms

/-!
# Changing the action grades of a concurrent effect algebra

Neel Krishnaswami, *ssa-v2*, concurrent model §5.14 and theorems §6.6 (X1).
The signature, interpretation and grade carrier stay fixed.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.ActionTransport
open Designated Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

/-- Alternative base-action generators for the same grade carrier and effect operations. -/
structure Actions (H : CEffAlg T) where
  act : ∀ {Γ : Ctx S} (f : S.EOp), Tm S .pure Γ (S.esrc f) → H.E Γ
  any : ∀ {Γ : Ctx S}, S.EOp → H.E Γ
  subst : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
    H.subst σ (act f v) = act f (v.subst σ)
  substAny : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (f : S.EOp), H.subst σ (any f) = any f
  congr : ∀ {Γ : Ctx S} (P : CAssn T Γ) (f : S.EOp) (v w : Tm S .pure Γ (S.esrc f)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) → H.le P (act f v) (act f w)
  nb : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), H.pred .nb (act f v)
  leAny : ∀ {Γ : Ctx S} (P : CAssn T Γ) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
    H.le P (act f v) (any f)

variable {H : CEffAlg T} (C : Actions H)

/-- All non-action fields, including order, substitution and the predicates, are shared. -/
abbrev Actions.source : CEffAlg T :=
  { H with act := C.act, actAny := C.any, subst_act := C.subst, subst_actAny := C.substAny,
           nb_act := C.nb, act_le_any := C.leAny, act_congr := C.congr }

/-- Retain the entire judgement, including its mode, flag and exact grade. -/
def Actions.map : CJudg T C.source → CJudg T H
  | .reg μ L r P ε => .reg μ L r P ε
  | .lab μ L t M => .lab μ L t M
  | .eqReg b L r s P => .eqReg b L r s P
  | .eqLab b L t u M => .eqLab b L t u M

/-- Pointwise bound on the target action at the current precondition. -/
def Actions.Bounded : Prop :=
  ∀ {Γ : Ctx S} (P : CAssn T Γ) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
    H.le P (H.act f v) (C.act f v)

/-- Either the action grade agrees or the rule set lets us weaken it. -/
def Actions.Allowed (R : Bool → CRuleD16 → Prop) : Prop :=
  ∀ {Γ : Ctx S} (P : CAssn T Γ) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
    H.act f v = C.act f v ∨ (R false .subEffectReg ∧ H.le P (H.act f v) (C.act f v))


end SSA.ActionTransport
