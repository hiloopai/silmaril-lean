module

public import Silmaril.SSA.HigherEEC.Kleisli
public import Silmaril.SSA.HigherEEC.ExpansionThms
public import Silmaril.SSA.StrongIndexed.Closed.Thms
public import Silmaril.SSA.StrongIndexed.Realization.Fragments

/-!
# Higher-order procedures in the closed indexed realization

Use the two equivalences and transported iterators of StrongIndexed.
The input and output ports may contain function types at arbitrary depth.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Realization

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
open _root_.SSA (Sig Model Distributive StrongElgotMonad)
open StrongIndexed (kdEquiv klEquiv realize_itD realize_itL)
open StrongIndexed.Closed (elgotModel actions hasFree)

noncomputable section

universe u v
variable {V : Type (max u v)} [Category.{v} V] [CartesianMonoidalCategory V]
  [Distributive V] [MonoidalClosed V] [HasEqualizers V]
  (L : StrongElgotMonad V) [HasCoequalizers L.toMonad.Algebra]

abbrev direct := kdEquiv L (actions L.toStrongMonad) (hasFree L.toStrongMonad)
abbrev label := klEquiv L (actions L.toStrongMonad) (hasFree L.toStrongMonad)

variable {S : Sig} (I : _root_.SSA.EEC.Interp S (elgotModel L))

/-- A stored direct procedure is an ordinary Kleisli function. -/
def retIso (p q : Ports S.Base) :
    vt I (.hom p.returns q.returns) ≅ (ihom (vt I p.payload)).obj (L.obj (vt I q.payload)) :=
  procedureIso (T := L.toStrongMonad) (direct L) (p.ret I) (q.ret I)

/-- Passing labels reverses the order of the two computation types. -/
def labIso (p q : Ports S.Base) :
    vt I (.hom q.labels p.labels) ≅ (ihom (vt I p.payload)).obj (L.obj (vt I q.payload)) :=
  procedureIso (M := (elgotModel L).toModel.dual) (T := L.toStrongMonad)
    (label L) (p.lab I) (q.lab I)

variable {K : Constants S} (e : Environment I K) {X : Value S.Base} (p q : Ports S.Base)

def retK (t : Term K X (.hom p.returns q.returns)) :
    vt I X ⊗ vt I p.payload ⟶ L.obj (vt I q.payload) :=
  procedure (T := L.toStrongMonad) (direct L) (p.ret I) (q.ret I) _ (eval I e t)

def labK (t : Term K X (.hom q.labels p.labels)) :
    vt I X ⊗ vt I p.payload ⟶ L.obj (vt I q.payload) :=
  procedure (M := (elgotModel L).toModel.dual) (T := L.toStrongMonad)
    (label L) (p.lab I) (q.lab I) _ (eval I e t)

theorem retIso_apply (t : Term K X (.hom p.returns q.returns)) :
    StrongIndexed.Closed.unc _ _ _ (eval I e t ≫ (retIso L I p q).hom) = retK L I e p q t :=
  procedureIso_apply (T := L.toStrongMonad) (direct L) (p.ret I) (q.ret I) _

theorem labIso_apply (t : Term K X (.hom q.labels p.labels)) :
    StrongIndexed.Closed.unc _ _ _ (eval I e t ≫ (labIso L I p q).hom) = labK L I e p q t :=
  procedureIso_apply (M := (elgotModel L).toModel.dual) (T := L.toStrongMonad)
    (label L) (p.lab I) (q.lab I) _

theorem retK_eq_iff (t u : Term K X (.hom p.returns q.returns)) :
    retK L I e p q t = retK L I e p q u ↔ eval I e t = eval I e u :=
  (procedure (T := L.toStrongMonad) (direct L) (p.ret I) (q.ret I) _).injective.eq_iff

theorem labK_eq_iff (t u : Term K X (.hom q.labels p.labels)) :
    labK L I e p q t = labK L I e p q u ↔ eval I e t = eval I e u :=
  (procedure (M := (elgotModel L).toModel.dual) (T := L.toStrongMonad)
    (label L) (p.lab I) (q.lab I) _).injective.eq_iff

theorem retK_map (w : Term K (.prod X p.payload) q.payload) :
    retK L I e p q (.mapRet p q w) = eval I e w ≫ L.unit _ :=
  procedure_pure (T := L.toStrongMonad) (direct L) (p.ret I) (q.ret I) _

theorem labK_map (w : Term K (.prod X p.payload) q.payload) :
    labK L I e p q (.mapLab p q w) = eval I e w ≫ L.unit _ :=
  procedure_pure (M := (elgotModel L).toModel.dual) (T := L.toStrongMonad)
    (label L) (p.lab I) (q.lab I) _

theorem retK_seq (r : Ports S.Base) (t : Term K X (.hom p.returns q.returns))
    (u : Term K X (.hom q.returns r.returns)) :
    retK L I e p r (.seq t u) =
      L.toIndexedElgotFreyd.bind (retK L I e p q t) (fst _ _ ▷ _ ≫ retK L I e q r u) :=
  procedure_seq (T := L.toStrongMonad) (direct L) (p.ret I) (q.ret I) (r.ret I) _ _

theorem labK_seq (r : Ports S.Base) (t : Term K X (.hom q.labels p.labels))
    (u : Term K X (.hom r.labels q.labels)) :
    labK L I e p r (.seq u t) =
      L.toIndexedElgotFreyd.bind (labK L I e p q t) (fst _ _ ▷ _ ≫ labK L I e q r u) :=
  procedure_seq (M := (elgotModel L).toModel.dual) (T := L.toStrongMonad)
    (label L) (p.lab I) (q.lab I) (r.lab I) _ _

/-- Both forms of feedback evaluate to the given monad's parameterized iteration. -/
theorem retK_iter (t : Term K X (.hom p.returns (.sum q.returns p.returns))) :
    retK L I e p q (.iter p q t) = L.toIndexedElgotFreyd.iter (retK L I e p (.branch q p) t) :=
  (congrArg (direct L).fwd (Model.toK_it (elgotModel L).itD (p.ret I) (q.ret I) (eval I e t))).trans
    (realize_itD L _ _ _)

theorem labK_fix (t : Term K X (.hom (.prod q.labels p.labels) p.labels)) :
    labK L I e p q (.fix q p t) = L.toIndexedElgotFreyd.iter (labK L I e p (.branch q p) t) :=
  (congrArg (label L).fwd (Model.toK_it (M := (elgotModel L).toModel.dual)
    (elgotModel L).itL (p.lab I) (q.lab I) (eval I e t))).trans (realize_itL L _ _ _)

section FirstOrder

open _root_.SSA (Eff Tm LTm)
open _root_.SSA.EEC (ofLTy)

abbrev directInterp := StrongIndexed.directInterp L (actions _) (hasFree _) I
abbrev labelInterp := StrongIndexed.labelInterp L (actions _) (hasFree _) I

private theorem compare {α β : Sort*} {γ : Sort _} {f : α → β} (hf : Function.Injective f)
    {a b : α} {x y : γ} (ha : HEq (f a) x) (hb : HEq (f b) y) : a = b ↔ x = y :=
  ⟨fun h => eq_of_heq (ha.symm.trans ((heq_of_eq (congrArg f h)).trans hb)),
    fun h => hf (eq_of_heq (ha.trans ((heq_of_eq h).trans hb.symm)))⟩

variable {Γ : _root_.SSA.Ctx S}

/-- Equality of direct programs is preserved and reflected in this model. -/
theorem direct_iff {ε ε' : Eff} {A : S.Ty} (a : Tm S ε Γ A) (b : Tm S ε' Γ A) :
    eval I e (.compute a.E) = eval I e (.compute b.E) ↔
      (directInterp L I).interp a = (directInterp L I).interp b :=
  (compute_iff I e _ _).trans (compare (fun _ _ h => (direct L).fwd_injective h)
    (StrongIndexed.interp_direct L _ _ I a) (StrongIndexed.interp_direct L _ _ I b))

theorem labels_iff {A B : S.LTy} (t u : LTm S Γ A (.lab B)) :
    eval I e (.compute t.toCmp) = eval I e (.compute u.toCmp) ↔
      (labelInterp L I).interpL t = (labelInterp L I).interpL u :=
  (compute_iff I e _ _).trans (compare (fun _ _ h => Model.toK_injective
    (M := (elgotModel L).toModel.dual) (I.lab (ofLTy B)) (I.lab (ofLTy A)) ((label L).fwd_injective h))
    (StrongIndexed.interp_label_lbl L _ _ I t) (StrongIndexed.interp_label_lbl L _ _ I u))

theorem region_iff {A : S.LTy} (t u : LTm S Γ A .reg) :
    eval I e (.compute t.toCmp) = eval I e (.compute u.toCmp) ↔
      (labelInterp L I).interpL t = (labelInterp L I).interpL u :=
  (compute_iff I e _ _).trans (compare (fun _ _ h => Model.toK₀_injective
    (M := (elgotModel L).toModel.dual) (I.lab (ofLTy A)) ((label L).fwd_injective h))
    (StrongIndexed.interp_label_reg L _ _ I t) (StrongIndexed.interp_label_reg L _ _ I u))

open Expansion

/-- The same comparison after eliminating all native instruction forms. -/
theorem expanded_direct_iff {ε ε' : Eff} {A : S.Ty} (a : Tm S ε Γ A) (b : Tm S ε' Γ A) :
    run I (expandC a.E) = run I (expandC b.E) ↔
      (directInterp L I).interp a = (directInterp L I).interp b := by
  rw [expandC_eq I (emptyEnv I) a.E, expandC_eq I (emptyEnv I) b.E, direct_iff]

theorem expanded_labels_iff {A B : S.LTy} (t u : LTm S Γ A (.lab B)) :
    run I (expandC t.toCmp) = run I (expandC u.toCmp) ↔
      (labelInterp L I).interpL t = (labelInterp L I).interpL u := by
  rw [expandC_eq I (emptyEnv I) t.toCmp, expandC_eq I (emptyEnv I) u.toCmp, labels_iff]

theorem expanded_region_iff {A : S.LTy} (t u : LTm S Γ A .reg) :
    run I (expandC t.toCmp) = run I (expandC u.toCmp) ↔
      (labelInterp L I).interpL t = (labelInterp L I).interpL u := by
  rw [expandC_eq I (emptyEnv I) t.toCmp, expandC_eq I (emptyEnv I) u.toCmp, region_iff]

end FirstOrder
end
end Silmaril.SSA.HigherEEC.Realization
