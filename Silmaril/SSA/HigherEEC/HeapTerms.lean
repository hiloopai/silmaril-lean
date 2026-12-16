module

public import Silmaril.SSA.HigherEEC.HeapModel
public import Silmaril.SSA.HigherEEC.Kleisli
public import Silmaril.SSA.Krishnaswami.Model.KleisliFragments.Thms
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Interpreting EEC† programs as resource commands

Use Neel Krishnaswami's copower comparison and his transport of the
first-order fragment interpretations. External function values, even
in a recursive payload, do not require a cartesian strength on heaps.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory
open _root_.SSA (Sig Model NomSepAlg Tm LTm Eff)
open _root_.SSA.EEC (ofLTy)
open HeapSlice (Family)

variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [HeapLocal.Store A H]
  (X : Family A H) {S : Sig} (I : _root_.SSA.EEC.Interp S (heapModel X))

noncomputable section

section Programs

variable {K : Constants S} (e : Environment I K) {G : Value S.Base} (p q : Ports S.Base)

/-- Maps on returners yield resource commands from the input payload to the output payload. -/
def heapRet (t : Term K G (.hom p.returns q.returns)) :
    vt I G × vt I p.payload ⟶ Action X true (vt I q.payload) :=
  indexedProcedure (heapDirect X true) (p.ret I) (q.ret I) _ (eval I e t)

/-- A map on labels runs the resource command in the opposite direction. -/
def heapLab (t : Term K G (.hom q.labels p.labels)) :
    vt I G × vt I p.payload ⟶ Action X true (vt I q.payload) :=
  indexedProcedure (M := (heapModel X).toModel.dual) (heapLabel X true)
    (p.lab I) (q.lab I) _ (eval I e t)

theorem heapRet_eq_iff (t u : Term K G (.hom p.returns q.returns)) :
    heapRet X I e p q t = heapRet X I e p q u ↔ eval I e t = eval I e u :=
  (indexedProcedure (heapDirect X true) (p.ret I) (q.ret I) _).injective.eq_iff

theorem heapLab_eq_iff (t u : Term K G (.hom q.labels p.labels)) :
    heapLab X I e p q t = heapLab X I e p q u ↔ eval I e t = eval I e u :=
  (indexedProcedure (M := (heapModel X).toModel.dual) (heapLabel X true)
    (p.lab I) (q.lab I) _).injective.eq_iff

theorem heapRet_map (w : Term K (.prod G p.payload) q.payload) :
    heapRet X I e p q (.mapRet p q w) = (actions X true).pure (eval I e w) :=
  (congrArg (heapDirect X true).fwd (mapRet_pure I e p q w)).trans ((heapDirect X true).fwd_pure _)

theorem heapLab_map (w : Term K (.prod G p.payload) q.payload) :
    heapLab X I e p q (.mapLab p q w) = (actions X true).pure (eval I e w) :=
  (congrArg (heapLabel X true).fwd (mapLab_pure I e p q w)).trans ((heapLabel X true).fwd_pure _)

theorem heapRet_seq (r : Ports S.Base) (t : Term K G (.hom p.returns q.returns))
    (u : Term K G (.hom q.returns r.returns)) (γ : vt I G) (i : vt I p.payload) :
    heapRet X I e p r (.seq t u) (γ, i) =
      feed X (heapRet X I e p q t (γ, i)) (fun j => heapRet X I e q r u (γ, j)) :=
  _root_.SSA.TypeModel.congr_app (indexedProcedure_seq (heapDirect X true)
    (p.ret I) (q.ret I) (r.ret I) (eval I e t) (eval I e u)) (γ, i)

theorem heapLab_seq (r : Ports S.Base) (t : Term K G (.hom q.labels p.labels))
    (u : Term K G (.hom r.labels q.labels)) (γ : vt I G) (i : vt I p.payload) :
    heapLab X I e p r (.seq u t) (γ, i) =
      feed X (heapLab X I e p q t (γ, i)) (fun j => heapLab X I e q r u (γ, j)) :=
  _root_.SSA.TypeModel.congr_app (indexedProcedure_seq (M := (heapModel X).toModel.dual)
    (heapLabel X true) (p.lab I) (q.lab I) (r.lab I) (eval I e t) (eval I e u)) (γ, i)

theorem heapRet_iter (t : Term K G (.hom p.returns (.sum q.returns p.returns))) :
    heapRet X I e p q (.iter p q t) = (heapIndexed X).iter (heapRet X I e p (.branch q p) t) :=
  (congrArg (heapDirect X true).fwd (Model.toK_it (heapModel X).itD
    (p.ret I) (q.ret I) (eval I e t))).trans (heap_itD X _)

theorem heapLab_fix (t : Term K G (.hom (.prod q.labels p.labels) p.labels)) :
    heapLab X I e p q (.fix q p t) = (heapIndexed X).iter (heapLab X I e p (.branch q p) t) :=
  (congrArg (heapLabel X true).fwd (Model.toK_it (M := (heapModel X).toModel.dual)
    (heapModel X).itL (p.lab I) (q.lab I) (eval I e t))).trans (heap_itL X _)

end Programs

section Fragments

def directInterp : _root_.SSA.Interp S (heapIndexed X) := I.toD.map (heapDirect X true)
def labelInterp : _root_.SSA.Interp S (heapIndexed X) := I.toL.map (heapLabel X true)

variable {Γ : _root_.SSA.Ctx S}

theorem interp_direct {ε : Eff} {B : S.Ty} (t : Tm S ε Γ B) :
    HEq ((heapDirect X true).fwd (I.interpC t.E)) ((directInterp X I).interp t) :=
  ((heapDirect X true).fwd_heq (I.ctx_toD Γ) (I.vt_toD B) (I.interpC_E t)).trans
    (I.toD.map_interp (K' := heapIndexed X) (heapDirect X true) (heap_itD X) t).symm

theorem interp_label {B C : S.LTy} (t : LTm S Γ B (.lab C)) :
    HEq ((heapLabel X true).fwd (I.kl (ofLTy B) (ofLTy C) t.toCmp)) ((labelInterp X I).interpL t) :=
  ((heapLabel X true).fwd_heq (_root_.SSA.HEqC.tensor_eq (I.ctx_toL Γ) (I.car_toL C)) (I.car_toL B)
    (I.kform_toCmp t)).trans (I.toL.map_interpL (K' := heapIndexed X) (heapLabel X true) (heap_itL X) t).symm

theorem interp_region {B : S.LTy} (r : LTm S Γ B .reg) :
    HEq ((heapLabel X true).fwd (I.kr (ofLTy B) r.toCmp)) ((labelInterp X I).interpL r) :=
  ((heapLabel X true).fwd_heq (I.ctx_toL Γ) (I.car_toL B) (I.kform_toCmp r)).trans
    (I.toL.map_interpL (K' := heapIndexed X) (heapLabel X true) (heap_itL X) r).symm

open _root_.SSA.EEC (vty ofTy)

variable (base : S.Base → Type)
  (pop : ∀ p : S.POp, vty (heapModel X).toModel base (ofTy (S.psrc p)) ⟶
    vty (heapModel X).toModel base (ofTy (S.ptrg p)))
  (op : ∀ f : S.EOp, vty (heapModel X).toModel base (ofTy (S.esrc f)) ⟶
    Action X true (vty (heapModel X).toModel base (ofTy (S.etrg f))))

/-- Use a single resource command for each instruction on both sides. -/
def heapInterp : _root_.SSA.EEC.Interp S (heapModel X) where
  base := base
  pop := pop
  eopD f := (heapDirect X true).inv (op f)
  eopL f := (heapLabel X true).inv (op f)

theorem heapInterp_direct (f : S.EOp) :
    HEq ((directInterp X (heapInterp X base pop op)).eop f) (op f) := by
  let J := heapInterp X base pop op
  exact ((heapDirect X true).fwd_heq (J.vt_toD _).symm (J.vt_toD _).symm
    (J.toD_eop_heq f).symm).trans (heq_of_eq ((heapDirect X true).fwd_inv (op f)))

theorem heapInterp_label (f : S.EOp) :
    HEq ((labelInterp X (heapInterp X base pop op)).eop f) (op f) := by
  let J := heapInterp X base pop op
  exact ((heapLabel X true).fwd_heq (J.vt_toL _).symm (J.vt_toL _).symm
    (J.toL_eop_heq f).symm).trans (heq_of_eq ((heapLabel X true).fwd_inv (op f)))

end Fragments
end
end Silmaril.SSA.HigherEEC.Structural
