module

public import Silmaril.SSA.SignatureTransport.Effects.Defs

/-!
# Restricting the annotated operation family

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open SSA.Ref (TyDen EnvDen)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

namespace Restriction

open Specified.Ref (OpSpecs)

/-- A preimage for the ghost sort of each operation in the image.
Other target operations need no such preimage. -/
structure GhostSort (K : OpSpecs V) where
  sort : S.EOp → S.Ty
  eqn : ∀ f, (K.sp (h.eop f)).G = h.ty (sort f)

variable {K : OpSpecs V} {Z : U.Ty}

/-- Present an argument, ghost parameter or result at its target sort. -/
def present (eq : Z = h.ty X) (x : p.model.ty X) : D.ty Z :=
  cast (congrArg D.ty eq.symm) (TyDen.toMap h.base D.base X x)

theorem present_smul (eq : Z = h.ty X) (π : FinPerm A) (x : p.model.ty X) :
    p.present eq (π • x) = π • p.present eq x := by
  cases eq
  exact TyDen.toMap_smul h.base D.base π X x

/-- All four sets of resource parts are kept at corresponding arguments.
The annotation object and its side condition are identical. -/
def spec (g : GhostSort V K) (f : S.EOp) : OpSpec (p.thread V) f where
  G := g.sort f
  Ann := (K.sp (h.eop f)).Ann
  nomAnn := (K.sp (h.eop f)).nomAnn
  side := (K.sp (h.eop f)).side
  side_smul := (K.sp (h.eop f)).side_smul
  pre a v e := (K.sp (h.eop f)).pre a (p.present (h.esrc f) v) (p.present (g.eqn f) e)
  post a v e x := (K.sp (h.eop f)).post a (p.present (h.esrc f) v)
    (p.present (g.eqn f) e) (p.present (h.etrg f) x)
  take a v e x := (K.sp (h.eop f)).take a (p.present (h.esrc f) v)
    (p.present (g.eqn f) e) (p.present (h.etrg f) x)
  put a v e x := (K.sp (h.eop f)).put a (p.present (h.esrc f) v)
    (p.present (g.eqn f) e) (p.present (h.etrg f) x)
  pre_smul π a v e r hr := by
    rw [present_smul, present_smul]
    exact (K.sp (h.eop f)).pre_smul π a _ _ r hr
  post_smul π a v e x r hr := by
    rw [present_smul, present_smul, present_smul]
    exact (K.sp (h.eop f)).post_smul π a _ _ _ r hr
  take_smul π a v e x r hr := by
    rw [present_smul, present_smul, present_smul]
    exact (K.sp (h.eop f)).take_smul π a _ _ _ r hr
  put_smul π a v e x r hr := by
    rw [present_smul, present_smul, present_smul]
    exact (K.sp (h.eop f)).put_smul π a _ _ _ r hr

/-- Restricted operation family, including the target freshness promises. -/
def specs (g : GhostSort V K) : OpSpecs (p.thread V) where
  sp := p.spec V g
  fresh f := K.fresh (h.eop f)

/-- Inverse image of the target region axioms. -/
def axioms (Ay : CAx V) : CAx (p.thread V) := fun L r s P =>
  Ay ((p.annotations V).label L) ((p.annotations V).term r) ((p.annotations V).term s)
    ((p.annotations V).assn P)

end Restriction
end SSA.SignatureTransport
