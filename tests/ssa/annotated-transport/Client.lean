module

import Silmaril.SSA.AnnotatedTransport.Thms
import Silmaril.SSA.ActionTransport.Read.Thms

/-!
# Transporting annotated operation rules

New Silmaril results for Neel Krishnaswami's `ssa-v2`, concurrent model
§5.14 and theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/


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

variable {G : OpSpecs T} {H : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}

-- Add arbitrary freshness promises while changing action grades.
-- This syntactic example makes no claim that the new promises are valid.
private def moreFresh (G : OpSpecs T) (P : S.EOp → Prop) : OpSpecs T :=
  { G with fresh := fun f => G.fresh f ∨ P f }

private theorem keepCall (P : S.EOp → Prop) {Γ : Ctx S} {f : S.EOp}
    {v : Tm S .pure Γ (S.esrc f)} {fresh : Bool} {perm : Prop} (a : Call G f v fresh) :
    Fits (moreFresh G P) f v fresh perm a.pre a.post :=
  ⟨⟨a.ann, a.ghost, a.frame, a.rest, a.side, a.exch, fun h => .inl (a.freshOp h)⟩,
    .inl rfl, .inl rfl⟩

private def regrade (C : ActionTransport.Actions H) : Grades C.source H where
  grade := id
  le h := h
  pred h := h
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

example (P : S.EOp → Prop) (C : ActionTransport.Actions H) (ok : C.Allowed R)
    {j : CJudg T C.source} (h : CDerOn G C.source Ax R j) :
    CDerOn (moreFresh G P) H Ax R (C.map j) := by
  let m : LogicMap G (moreFresh G P) C.source H Ax Ax R :=
    { toGrades := regrade C
      fx := fun _ _ _ => rfl
      axioms := by intros; assumption
      typing := fun _ _ _ _ a => keepCall P a
      effect := by
        intro fresh hc Γ f v a ε
        exact GradeFits.seq (H := H) (ok a.pre f v) ε
      equation := fun _ _ _ _ a => keepCall P a }
  have ht := m.transport h
  cases j <;> exact ht

open Designated.SC.Std ActionTransport

-- The existing counterexample excludes
-- every transport certificate that keeps this particular judgement.
example {Ax : CAx (thr A)}
    (m : LogicMap (specs A).lift (specs A).lift (Read.actions A).source (eff A) Ax Ax Read.rules) :
    m.toGrades.map (Read.judgement A) ≠ (Read.actions A).map (Read.judgement A) := by
  intro eq
  exact Read.no_target (eq ▸ m.transport Read.source)

end SSA.AnnotatedTransport
