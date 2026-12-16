module

public import Silmaril.Calculi.SSABridge.EEC.Defs
import Silmaril.SSA.Krishnaswami.Model.KleisliFragments.Thms

public section

namespace Silmaril.Calculi.SSABridge.Relational.EEC.Proofs

open SSA.TypeModel
open Isotope Isotope.Morphism.SSAIter

universe u

variable {S : SSA.Sig} (I : SSA.EEC.Interp S relElgot.{u})
  {Γ K : SSA.Ctx S} {ε : SSA.Eff} {A : S.Ty} {L : S.LTy} {P : S.CTy}

private theorem heq_iff {X Y : Sort u} {a b : X} {x y : Y} (h : HEq a x) (k : HEq b y) :
    a = b ↔ x = y :=
  ⟨fun e => eq_of_heq (h.symm.trans ((heq_of_eq e).trans k)),
   fun e => eq_of_heq (h.trans ((heq_of_eq e).trans k.symm))⟩

private theorem direct_eq (a b : SSA.Tm S ε Γ A) :
    I.interpC a.E = I.interpC b.E ↔ (direct I).interp a = (direct I).interp b := by
  have transport (t : SSA.Tm S ε Γ A) :
      HEq ((direct I).interp t) (relEquivD.fwd (I.toD.interp t)) :=
    I.toD.map_interp relEquivD (fun _ => relEquivD.fwd_inv _) t
  rw [heq_iff (I.interpC_E a) (I.interpC_E b), heq_iff (transport a) (transport b)]
  exact ⟨congrArg _, relEquivD.fwd_injective⟩

private theorem label_eq (a b : SSA.LTm S Γ L P) :
    I.interpC a.toCmp = I.interpC b.toCmp ↔ (labels I).interpL a = (labels I).interpL b := by
  have transport (t : SSA.LTm S Γ L P) :
      HEq ((labels I).interpL t) (I.toL.mapL relEquivL P (I.toL.interpL t)) :=
    I.toL.map_interpL relEquivL (fun _ => relEquivL.fwd_inv _) t
  rw [heq_iff (transport a) (transport b)]
  have inject : I.toL.mapL relEquivL P (I.toL.interpL a) = I.toL.mapL relEquivL P (I.toL.interpL b) ↔
      I.toL.interpL a = I.toL.interpL b := by
    cases P <;> exact ⟨relEquivL.fwd_injective, congrArg _⟩
  rw [inject, ← heq_iff (I.kform_toCmp a) (I.kform_toCmp b)]
  cases P with
  | reg =>
    let c := I.lab (SSA.EEC.ofLTy L)
    exact ⟨congrArg (SSA.Model.toK₀ (M := relElgot.toModel.dual) c),
      SSA.Model.toK₀_injective (M := relElgot.toModel.dual) c⟩
  | lab M =>
    let c := I.lab (SSA.EEC.ofLTy M)
    let d := I.lab (SSA.EEC.ofLTy L)
    exact ⟨congrArg (SSA.Model.toK (M := relElgot.toModel.dual) c d),
      SSA.Model.toK_injective (M := relElgot.toModel.dual) c d⟩

theorem direct_iff (a b : SSA.Tm S ε Γ A) :
    I.interpC a.E = I.interpC b.E ↔ ∀ γ : (direct I).ctx Γ, ∀ l v,
      jumps (direct I) (toRegion a) γ l v ↔ jumps (direct I) (toRegion b) γ l v :=
  (direct_eq I a b).trans (interp_eq_iff (direct I) a b)

theorem labels_iff (a b : SSA.LTm S Γ L P) :
    I.interpC a.toCmp = I.interpC b.toCmp ↔ ∀ γ : (labels I).ctx (P.ext Γ), ∀ l v,
      jumps (labels I) (labelRegion a) γ l v ↔ jumps (labels I) (labelRegion b) γ l v := by
  rw [label_eq]
  refine Iff.trans ?_ (interp_eq_iff (labels I) a.D b.D)
  cases P with
  | reg => rw [SSA.Interp.interp_D_reg, SSA.Interp.interp_D_reg]
  | lab => rw [SSA.Interp.interp_D_lbl, SSA.Interp.interp_D_lbl]

theorem records_iff (r t : SSA.Reg S Γ (SSA.lty K)) :
    I.interpC r.toCmp = I.interpC t.toCmp ↔ ∀ γ : (labels I).ctx Γ, ∀ l v,
      jumps (labels I) (recordRegion r) γ l v ↔ jumps (labels I) (recordRegion t) γ l v :=
  (label_eq I r t).trans (record_interp_eq_iff (labels I) r t)

private theorem graph_eq (J : SSA.Interp S rel.{u}) (a : SSA.Tm S ε Γ A) :
    graph J Γ A (toRegion a) = J.interp a := by
  funext γ
  exact Set.ext (packed_region_iff J a γ)

theorem direct_graph (a : SSA.Tm S ε Γ A) :
    HEq (graph (direct I) Γ A (toRegion a)) (relEquivD.fwd (I.interpC a.E)) := by
  rw [graph_eq]
  exact (I.toD.map_interp relEquivD (fun _ => relEquivD.fwd_inv _) a).trans
    (relEquivD.fwd_heq (I.ctx_toD Γ) (I.vt_toD A) (I.interpC_E a)).symm

theorem region_graph (r : SSA.Reg S Γ L) :
    HEq (graph (labels I) Γ L.erase (labelRegion r)) (relEquivL.fwd (I.kr (SSA.EEC.ofLTy L) r.toCmp)) := by
  rw [labelRegion, graph_eq, SSA.Interp.interp_D_reg]
  exact (I.toL.map_interpL relEquivL (fun _ => relEquivL.fwd_inv _) r).trans
    (relEquivL.fwd_heq (I.ctx_toL Γ) (I.car_toL L) (I.kr_toCmp r)).symm

theorem label_graph {M : S.LTy} (t : SSA.Lbl S Γ L M) :
    HEq (graph (labels I) (M.erase :: Γ) L.erase (labelRegion t))
      (relEquivL.fwd (I.kl (SSA.EEC.ofLTy L) (SSA.EEC.ofLTy M) t.toCmp)) := by
  rw [labelRegion, graph_eq, SSA.Interp.interp_D_lbl]
  exact (I.toL.map_interpL relEquivL (fun _ => relEquivL.fwd_inv _) t).trans
    (relEquivL.fwd_heq (SSA.HEqC.tensor_eq (I.ctx_toL Γ) (I.car_toL M)) (I.car_toL L) (I.kl_toCmp t)).symm

theorem values_iff (a b : SSA.Tm S .pure Γ A) :
    I.interpV a.toVal = I.interpV b.toVal ↔ ∀ γ : (direct I).ctx Γ, ∀ v,
      LambdaSSA.Semantics.Tm.Eval (step (direct I)) (envOfBound (environment (direct I) Γ γ))
        (toExpr a) () v () ↔
      LambdaSSA.Semantics.Tm.Eval (step (direct I)) (envOfBound (environment (direct I) Γ γ))
        (toExpr b) () v () := by
  have transfer (v : SSA.Tm S .pure Γ A) : HEq (I.interpV v.toVal) ((direct I).interpP v) :=
    (I.interpV_toD v).trans (I.toD.map_interpP relEquivD v).symm
  rw [heq_iff (transfer a) (transfer b)]
  simp only [expr_iff]
  constructor
  · intro h; rw [h]
    exact fun _ _ => Iff.rfl
  · intro h
    apply hom_ext'
    intro γ
    exact pack_injective (direct I) A ((h γ _).2 rfl)

end Silmaril.Calculi.SSABridge.Relational.EEC.Proofs
