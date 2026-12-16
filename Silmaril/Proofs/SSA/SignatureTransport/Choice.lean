module

public import Silmaril.Proofs.SSA.SignatureTransport.Equations
import Silmaril.SSA.Krishnaswami9BA.Sig.Transport.Thms

/-!
# Preservation of the designated choice

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). Adapts the erased map of choice from his
`Generic/Calculus/Sig/Transport` to annotated terms. See `NOTICES/KrishnaswamiSSA`.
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

namespace Proofs

variable {ξ : Comp Γ} {Ξ : Ctx U} {ζ : Comp Ξ} {k : U.LTy}

private theorem unit (F : S.Flip) :
    Tm.castTy (h.esrc F.op).symm (value h ξ F.unit) = (h.flip F).unit := by
  unfold value
  generalize marks_ctx h ξ = e
  generalize (marks h ξ).ctx = Δ' at e ⊢
  cases e; exact Sig.Flip.unit_map h F

private theorem castTy (e : X = Y) (v : Tm S .pure ξ.ctx X) :
    value h ξ (Tm.castTy e v) = Tm.castTy (congrArg h.ty e) (value h ξ v) := by
  cases e; rfl

private theorem cast_case {Z Z' : U.Ty} (e : Z' = Z) (a : Z = .sum .unit .unit)
    (b : Z' = .sum .unit .unit) (r s : CTm V Ξ ζ k .reg) :
    castBody e.symm (.case (Tm.castTy a (.var .z)) r.wk.wk s.wk.wk) =
      .case (Tm.castTy b (.var .z)) r.wk.wk s.wk.wk := by
  cases e; rfl

private noncomputable def branch (F : U.Flip) (r s : CTm V Ξ ζ k .reg) : CTm V Ξ ζ k .reg :=
  .op F.op F.unit (.case F.scrut r.wk.wk s.wk.wk)

private theorem active {F F' : U.Flip} (e : F.op = F'.op) : F = F' := by
  cases F; cases F'; cases e; rfl

theorem choice (r s : CTm (p.thread V) Γ ξ l .reg) :
    (p.annotations V).term (CTm.choice r s) =
      CTm.choice ((p.annotations V).term r) ((p.annotations V).term s) := by
  change _ = branch V B'.flip _ _
  rw [← active (F := h.flip B.flip) (F' := B'.flip) p.flip]
  simp only [CTm.choice, Annotations.term, unit, term_wk p V, Sig.Flip.scrut, castTy, value_z]
  exact congrArg _ (cast_case V (h.etrg B.flip.op) (congrArg h.ty B.flip.trg)
    (h.flip B.flip).trg _ _)

end Proofs

end SSA.SignatureTransport
