module

public import Silmaril.SSA.SignatureTransport.Strict.Defs
import Silmaril.Proofs.SSA.SignatureTransport.PullSpec

/-!
# Strict X1 for the restriction of a target logic

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

namespace Restriction

open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)
open AnnotatedTransport (Call Fits)

variable {K : OpSpecs V} (g : GhostSort V K) (H : CEffAlg V) (Ay : CAx V)
  (R : Bool → CRuleD16 → Prop)

/-- The whole source specification is obtained from the target. Every
framed exchange then fits, with no consequence rule. -/
theorem exact_fit {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} {fr : Bool} {permit : Prop}
    (a : Call (p.specs V g) f v fr) :
    Fits K (h.eop f) (argument h f v) fr permit ((p.annotations V).assn a.pre) (p.post V f a.post) :=
  Proofs.exact_fit p V g a

/-- A grade at the restricted context already belongs to the target. -/
noncomputable def grades : Grades p V (p.effects V H) H where
  grade := id
  le hl := hl
  pred hp := hp
  one := rfl
  observe := rfl
  fork := rfl
  newlock := rfl
  wk _ := rfl
  seq _ _ := rfl
  join _ _ := rfl
  par _ _ := rfl
  joinT _ := rfl
  detach _ := rfl
  acquire _ := rfl
  acquire1 _ := rfl
  release _ := rfl
  destroy _ := rfl

/-- Canonical logic morphism for any rule selection. -/
noncomputable def strict :
    LogicMap p V (p.specs V g) K (p.effects V H) H (p.axioms V Ay) Ay R where
  toGrades := p.grades V H
  fx _ _ _ := rfl
  axioms := by intros; assumption
  typing := fun _ _ _ _ a => p.exact_fit V g a
  effect := fun _ _ _ _ _ _ => .inl rfl
  equation := fun _ _ _ _ a => p.exact_fit V g a

/-- X1 from the restriction of a target logic. No closure of the rule
selection is needed, even when the two equation flags allow different rules. -/
theorem transport {j : CJudg (p.thread V) (p.effects V H)}
    (d : CDerOn (p.specs V g) (p.effects V H) (p.axioms V Ay) R j) :
    CDerOn K H Ay R ((p.annotations V).image id j) :=
  (p.strict V g H Ay R).transport d

/-- In §5.14 the source may have fewer axioms than the restriction.
Even this inclusion is needed only if a law rule is selected. -/
theorem transport_of_axioms {Ax : CAx (p.thread V)}
    (ha : ∀ {b : Bool}, R b .law → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
      {L : LTyR (p.thread V).parts Γ l} {r s : CTm (p.thread V) Γ ξ l .reg}
      {P : CAssn (p.thread V) Γ}, Ax L r s P → p.axioms V Ay L r s P)
    {j : CJudg (p.thread V) (p.effects V H)} (d : CDerOn (p.specs V g) (p.effects V H) Ax R j) :
    CDerOn K H Ay R ((p.annotations V).image id j) := by
  let m : LogicMap p V (p.specs V g) K (p.effects V H) H Ax Ay R :=
    { p.strict V g H Ay R with axioms := ha }
  exact m.transport d

/-- Change the logic over the restricted model first, then change the
erased signature. This also allows a subset of the pulled-back axioms. -/
theorem transport_via {G : OpSpecs (p.thread V)} {E : CEffAlg (p.thread V)}
    {Ax : CAx (p.thread V)}
    (m : AnnotatedTransport.LogicMap G (p.specs V g) E (p.effects V H) Ax (p.axioms V Ay) R)
    {j : CJudg (p.thread V) E} (d : CDerOn G E Ax R j) :
    CDerOn K H Ay R ((p.annotations V).image m.grade j) := by
  have ht := p.transport V g H Ay R (m.transport d)
  cases j <;> exact ht

end Restriction
end SSA.SignatureTransport
