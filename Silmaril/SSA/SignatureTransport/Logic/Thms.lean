module

public import Silmaril.SSA.SignatureTransport.Logic.Defs
import Silmaril.Proofs.SSA.SignatureTransport.Transport

/-!
# Guarded derivability across signatures

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)

variable {p V} {G : OpSpecs (p.thread V)} {K : OpSpecs V} {E : CEffAlg (p.thread V)} {H : CEffAlg V}
  {Ax : CAx (p.thread V)} {Ay : CAx V} {R : Bool → CRuleD16 → Prop}
  (m : LogicMap p V G K E H Ax Ay R)

/-- X1 for the guarded calculus. The rule selection and flags are identical.
In particular, the conclusion keeps the specified image grade. -/
theorem LogicMap.transport {j : CJudg (p.thread V) E} (d : CDerOn G E Ax R j) :
    CDerOn K H Ay R ((p.annotations V).image m.grade j) :=
  Proofs.transport m d

variable (p V)

/-- The name condition at the guarded uniformity rule follows for pure terms. -/
theorem Restriction.keepsNames {ξ : Comp Γ} {k : S.LTy} {t : CTm (p.thread V) Γ ξ l (.lab k)}
    {M : LTyR (p.thread V).parts Γ k} (hp : t.Pure) (hn : t.KeepsNames M) :
    ((p.annotations V).term t).KeepsNames ((p.annotations V).label M) :=
  Proofs.keepsNames p V hp hn

theorem Restriction.choice {ξ : Comp Γ} (r s : CTm (p.thread V) Γ ξ l .reg) :
    (p.annotations V).term (CTm.choice r s) =
      CTm.choice ((p.annotations V).term r) ((p.annotations V).term s) :=
  Proofs.choice p V r s

end SSA.SignatureTransport
