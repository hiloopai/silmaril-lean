module

public import Silmaril.Calculi.SSABridge.EEC.Defs
public import Silmaril.SSA.Krishnaswami.EEC.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Trans.EmbedSubst.Thms
import Silmaril.Proofs.Calculi.SSABridge.EEC

/-! # The direct and label embeddings into Neel Krishnaswami's EEC†

All results concern the relational model. Heterogeneous equalities in the
graph theorems account for different recursive presentations of the input
and result types.
-/

public section

namespace Silmaril.Calculi.SSABridge.Relational.EEC

open SSA.TypeModel
open Isotope Isotope.Morphism.SSAIter

universe u

variable {S : SSA.Sig} (I : SSA.EEC.Interp S relElgot.{u})
  {Γ K : SSA.Ctx S} {ε : SSA.Eff} {A : S.Ty} {L : S.LTy} {P : S.CTy}

/-- Read the direct EEC relation from the compiled region. -/
theorem direct_graph (a : SSA.Tm S ε Γ A) :
    HEq (graph (direct I) Γ A (toRegion a)) (relEquivD.fwd (I.interpC a.E)) :=
  Proofs.direct_graph I a

/-- Read a region's relation from its whole label tag at exit zero. -/
theorem region_graph (r : SSA.Reg S Γ L) :
    HEq (graph (labels I) Γ L.erase (labelRegion r)) (relEquivL.fwd (I.kr (SSA.EEC.ofLTy L) r.toCmp)) :=
  Proofs.region_graph I r

/-- Supply the label argument at index zero. -/
theorem label_graph {M : S.LTy} (t : SSA.Lbl S Γ L M) :
    HEq (graph (labels I) (M.erase :: Γ) L.erase (labelRegion t))
      (relEquivL.fwd (I.kl (SSA.EEC.ofLTy L) (SSA.EEC.ofLTy M) t.toCmp)) :=
  Proofs.label_graph I t

/-- Pure EEC value equality is exactly agreement of the compiled expressions. -/
theorem values_iff (a b : SSA.Tm S .pure Γ A) :
    I.interpV a.toVal = I.interpV b.toVal ↔ ∀ γ : (direct I).ctx Γ, ∀ v,
      LambdaSSA.Semantics.Tm.Eval (step (direct I)) (envOfBound (environment (direct I) Γ γ))
        (toExpr a) () v () ↔
      LambdaSSA.Semantics.Tm.Eval (step (direct I)) (envOfBound (environment (direct I) Γ γ))
        (toExpr b) () v () :=
  Proofs.values_iff I a b

/-- Recover equality of the original EEC arrows, including the direct return object. -/
theorem direct_iff (a b : SSA.Tm S ε Γ A) :
    I.interpC a.E = I.interpC b.E ↔ ∀ γ : (direct I).ctx Γ, ∀ l v,
      jumps (direct I) (toRegion a) γ l v ↔ jumps (direct I) (toRegion b) γ l v :=
  Proofs.direct_iff I a b

/-- Use the label interpretation of effectful instructions, even for ordinary regions. -/
theorem labels_iff (a b : SSA.LTm S Γ L P) :
    I.interpC a.toCmp = I.interpC b.toCmp ↔ ∀ γ : (labels I).ctx (P.ext Γ), ∀ l v,
      jumps (labels I) (labelRegion a) γ l v ↔ jumps (labels I) (labelRegion b) γ l v :=
  Proofs.labels_iff I a b

/-- Use jumps to numbered exits without collapsing their payloads. -/
theorem records_iff (r t : SSA.Reg S Γ (SSA.lty K)) :
    I.interpC r.toCmp = I.interpC t.toCmp ↔ ∀ γ : (labels I).ctx Γ, ∀ l v,
      jumps (labels I) (recordRegion r) γ l v ↔ jumps (labels I) (recordRegion t) γ l v :=
  Proofs.records_iff I r t

variable {U : SSA.EEC.Side S} {Δ : SSA.Ctx S}

theorem direct_of_eq (hU : I.Validates U) {a b : SSA.Tm S ε Γ A} (e : SSA.EEC.CEq U a.E b.E) :
    ∀ γ : (direct I).ctx Γ, ∀ l v, jumps (direct I) (toRegion a) γ l v ↔ jumps (direct I) (toRegion b) γ l v :=
  (direct_iff I a b).1 (SSA.EEC.Interp.sound_cmp hU e)

theorem labels_of_eq (hU : I.Validates U) {a b : SSA.LTm S Γ L P} (e : SSA.EEC.CEq U a.toCmp b.toCmp) :
    ∀ γ : (labels I).ctx (P.ext Γ), ∀ l v,
      jumps (labels I) (labelRegion a) γ l v ↔ jumps (labels I) (labelRegion b) γ l v :=
  (labels_iff I a b).1 (SSA.EEC.Interp.sound_cmp hU e)

/-- Compare an EEC value substitution with compiled jumps at the reindexed input. -/
theorem records_subst_iff (r : SSA.Reg S Γ (SSA.lty K)) (t : SSA.Reg S Δ (SSA.lty K)) (σ : SSA.Subst Γ Δ) :
    I.interpC (r.toCmp.subst σ.emb) = I.interpC t.toCmp ↔ ∀ γ : (labels I).ctx Δ, ∀ l v,
      jumps (labels I) (recordRegion r) ((labels I).subst σ γ) l v ↔ jumps (labels I) (recordRegion t) γ l v := by
  rw [← SSA.LTm.toCmp_subst, records_iff]
  simp only [jumps, subst_record_iff]

/-- Stoup substitution plugs a label into the distinguished continuation. -/
theorem labels_ssubst_iff {M : S.LTy} (a : SSA.LTm S Γ L P) (t : SSA.Lbl S Γ M L) (b : SSA.LTm S Γ M P) :
    I.interpC (a.toCmp.ssubst t.toCmp) = I.interpC b.toCmp ↔ ∀ γ : (labels I).ctx (P.ext Γ), ∀ l v,
      jumps (labels I) (labelRegion (a.ssubst t)) γ l v ↔ jumps (labels I) (labelRegion b) γ l v := by
  rw [← SSA.LTm.toCmp_ssubst, labels_iff]

end Silmaril.Calculi.SSABridge.Relational.EEC
