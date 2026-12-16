module

public import Silmaril.SSA.AnnotatedTransport.Logic.Defs
import Silmaril.Proofs.SSA.AnnotatedTransport.Logic

/-!
# Changing the annotated logic of a thread model

New Silmaril results for Neel Krishnaswami's `ssa-v2`, concurrent model
§5.14 and theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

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

variable {E H : CEffAlg T} {G K : OpSpecs T} {Ax Ay : CAx T}
  {R : Bool → CRuleD16 → Prop}

variable (m : LogicMap G K E H Ax Ay R)

/-- Transport all four guarded judgements with the original rule set. -/
theorem LogicMap.transport {j : CJudg T E} (h : CDerOn G E Ax R j) :
    CDerOn K H Ay R (m.toGrades.map j) :=
  Proofs.transport m h

end SSA.AnnotatedTransport
