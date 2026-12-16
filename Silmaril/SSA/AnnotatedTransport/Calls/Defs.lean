module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms

/-!
# Transporting annotated operation rules

New Silmaril results for Neel Krishnaswami's `ssa-v2`, concurrent model
§5.14 and theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.AnnotatedTransport

open Designated.Ref
open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)
open Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

/-- The data at one application of an annotated operation rule. The flag
`fresh` selects the rule that adds freshness to the continuation. -/
structure Call (G : OpSpecs T) {Γ : Ctx S} (f : S.EOp)
    (v : Tm S .pure Γ (S.esrc f)) (fresh : Bool) where
  ann : (G.sp f).AnnIn Γ
  ghost : Tm S .pure Γ (G.sp f).G
  frame : CAssn T Γ
  rest : CAssn T (S.etrg f :: Γ)
  side : ∀ γ, (G.sp f).side (ann.at γ)
  exch : OpSpec.Exch ann v ghost frame rest
  freshOp : fresh = true → G.fresh f

variable {G : OpSpecs T} {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
  {fresh : Bool}

/-- The precondition includes the supplied frame. -/
def Call.pre (a : Call G f v fresh) : CAssn T Γ :=
  (OpSpec.preAt a.ann v a.ghost).star a.frame

/-- The continuation sees the remainder of the exchange and any freshness fact. -/
def Call.post (a : Call G f v fresh) : CAssn T (S.etrg f :: Γ) :=
  let Q := (OpSpec.postAt a.ann v a.ghost).star a.rest
  if fresh then Q.and Assn.fresh else Q

/-- Exact agreement needs no extra rule. Otherwise use consequence
in the indicated direction with the corresponding permission. -/
def Adapts (permission : Prop) (P Q : CAssn T Γ) : Prop :=
  P = Q ∨ permission ∧ P.Entails Q

/-- A target call that can serve an input and a continuation. -/
def Fits (G : OpSpecs T) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (fresh : Bool) (permission : Prop) (P : CAssn T Γ) (Q : CAssn T (S.etrg f :: Γ)) : Prop :=
  ∃ a : Call G f v fresh, Adapts permission P a.pre ∧ Adapts permission a.post Q

/-- Agreement or a bound with permission for a single effect weakening. -/
def GradeFits (H : CEffAlg T) (permission : Prop) (P : CAssn T Γ)
    (actual requested : H.E Γ) : Prop :=
  actual = requested ∨ permission ∧ H.le P actual requested

end SSA.AnnotatedTransport
