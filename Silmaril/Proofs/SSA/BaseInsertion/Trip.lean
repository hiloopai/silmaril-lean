module

public import Silmaril.SSA.BaseInsertion.Defs
import Silmaril.Proofs.SSA.BaseInsertion.Pointer

/-!
# Read-only typing at the closed boundary

New proofs for Neel Krishnaswami's *ssa-v2*, theory §1.6. Compare the trip
with fresh-name cancellation before imposing the heap invariant.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Proofs

open Nom Ref SepAlg SSA.Std BaseStructure Weakening

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

abbrev anyExit : LTyR (model N) Γ finish := .arr .unit .top .one
abbrev stop : RTm (model N) Γ finish .reg := .app .stoup .unit

theorem stop_type {m : Mode} (P : Assn (model N) Γ) :
    Der (Weakening.specs N) (HeapTypicality.effects N) (.reg m anyExit stop P Fx.one) :=
  .conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial)

private theorem determinate (v : Tm sig .pure Γ value) :
    ∀ δ : (model N).env (.unit :: Γ),
      (((pointed N v).wk.wk (A := .unit)).fam δ).Determinate := by
  rintro δ w p q p' q' x y hj hk ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have e : a = b := Val.name.inj (ha.symm.trans hb)
  subst b
  exact ⟨rfl, join_cancel hj hk⟩

private theorem borrow_type (v : Tm sig .pure Γ value) (P : Assn (model N) Γ) :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part anyExit (borrow N v) P Fx.none) := by
  refine .subEffectReg (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both Fx.one) ?_)
    (Fx.le_none _)
  exact .exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) .unit (determinate v) (stop_type _)

private abbrev useCell : RTm (model N) Γ finish (.lab (.arr value)) := .lam (borrow N (.var .z))
abbrev accepts : LTyR (model N) Γ (.arr value) := .arr value .top .none

private theorem use_type :
    Der (Weakening.specs N) (HeapTypicality.effects N) (.lab .part (anyExit (Γ := Γ)) useCell accepts) :=
  .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.none) (borrow_type _ _)

private theorem use_wk {A : sig.Ty} : (useCell (N := N) (Γ := Γ)).wk (A := A) = useCell := by
  simp only [useCell, borrow, RTm.wk, RTm.ren, Tm.ren]
  congr 2
  · refine Assn.ext fun ⟨⟨δ, v⟩, u⟩ => ?_
    simp only [Assn.ren, Assn.map, Assn.wk, pointed, Model.val, Model.var]
    rw [Model.renEnv_lift, Model.renEnv_lift]
  · congr 1
    refine Assn.ext fun ⟨⟨⟨δ, v⟩, u⟩, u'⟩ => ?_
    simp only [Assn.ren, Assn.map, Assn.wk, pointed, Model.val, Model.var]
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_lift]

private theorem borrow_subst (v : Tm sig .pure Γ value) :
    (borrow N (.var .z)).subst₁ v = borrow N v := by
  simp only [borrow, RTm.subst₁, RTm.subst, Tm.subst]
  congr 1
  · refine Assn.ext fun ⟨δ, u⟩ => ?_
    simp only [Assn.substS, Assn.map, Assn.wk, pointed, Model.val, Model.var]
    rw [Model.substEnv_lift, Model.substEnv_cons]
  · congr 1
    refine Assn.ext fun ⟨⟨δ, u⟩, u'⟩ => ?_
    simp only [Assn.substS, Assn.map, Assn.wk, pointed, Model.val, Model.var]
    rw [Model.substEnv_lift, Model.substEnv_lift, Model.substEnv_cons]

private theorem avail :
    ((pointed N (ptr (Γ := [loc]) .z)).wk (A := .unit)).AvailNu := by
  intro γ w a _ ha
  refine ⟨(), _, ⟨a, ?_, rfl⟩, _, Heap.join_single (fun h => ha (Heap.dom_subset_supp w h)) _⟩
  rw [val_ptr]
  rfl

theorem relax {m : Mode} {r : RTm (model N) Γ (.arr value) .reg} {ε : Fx}
    (d : Der (Weakening.specs N) (HeapTypicality.effects N) (.reg m (.arr value .top .one) r .emp ε)) :
    Der (Weakening.specs N) (HeapTypicality.effects N) (.reg m accepts r .emp Fx.none) := by
  have h := Der.thenReg d Fx.none
  change Der (Weakening.specs N) (HeapTypicality.effects N) (.reg m (anyValue.seq .none) r .emp (ε.both .none)) at h
  rw [Standard.seq_none] at h
  exact .subEffectReg h (Fx.le_none _)

private theorem direct_cancel :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg anyExit (.slet useCell (direct N)) stop .emp) := by
  have start := Der.sletReg use_type (relax (direct_type (N := N)))
  have call : Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part (anyExit (Γ := [loc])) (.app useCell (ptr .z)) (.and .emp .fresh) Fx.none) :=
    .conseq (.app use_type (ptr .z) (Fx.le_refl _)) (fun _ _ _ => trivial)
  have h := borrow_type (N := N) (ptr (Γ := [loc]) .z) (.and .emp .fresh)
  have β := Der.arrBeta (𝓔 := HeapTypicality.effects N) (ε' := Fx.none) call (by rwa [borrow_subst])
  rw [borrow_subst] at β
  have step : (direct N).ssubst useCell = .new (.app useCell (ptr .z)) := by
    simp only [direct, RTm.ssubst, use_wk]
  have cut := Der.stoupBetaReg (𝓔 := HeapTypicality.effects N) (ε' := Fx.detNb.both Fx.none) start
    (by rw [step]; exact .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none) call)
  rw [step] at cut
  exact .transReg cut (.transReg (.congNew β) (.newInhaleExhale stop avail (determinate _)
    (.new (𝓔 := HeapTypicality.effects N) (ε := Fx.none) h) (stop_type _)))

theorem trip_eq :
    Der (Weakening.specs N) (HeapTypicality.effects N) (.eqReg anyExit (trip N) stop .emp) :=
  .transReg (.congSletReg (.reflLab use_type) (.effEq pointer_eq rfl)) direct_cancel

/-- Frame the empty input at an exit accepting any heap. -/
theorem any_frame {m : Mode} {q : RTm (model N) Γ finish .reg} {ε : Fx}
    (d : Der (Weakening.specs N) (HeapTypicality.effects N) (.reg m anyExit q .emp ε)) :
    Der (Weakening.specs N) (HeapTypicality.effects N) (.reg m anyExit q .top ε) :=
  .narrowReg (.conseq (.frameReg d .top) (fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩))
    (.arr (fun _ _ _ => trivial) (Fx.le_refl _))

private theorem unit_support (u : (model N).ty .unit) : supp (𝔸 := N) u = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => Subsingleton.elim _ _))

variable {m : Mode} {q : RTm (model N) [] finish .reg}

private theorem watched (hq : Der (Weakening.specs N) (HeapTypicality.effects N) (.reg m anyExit q .emp Fx.one)) :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg m (anyExit (Γ := [.unit])) (.observe .unit .top q.wk.wk) .top Fx.one) := by
  have d := weaken_nameFree (heapSubst N) (weaken_nameFree (heapSubst N) (any_frame hq) .unit unit_support)
    .unit unit_support
  refine .subEffectReg (.conseq (.observe (𝓔 := HeapTypicality.effects N) (ε := Fx.one)
    (F := .emp) .unit (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (.conseq d (fun _ _ _ => trivial))) (fun _ w _ => ⟨w, emp, trivial, rfl, join_emp w⟩)) ?_
  exact Fx.le_both (Fx.le_refl _) (Fx.le_refl _)

theorem watch_type (hq : Der (Weakening.specs N) (HeapTypicality.effects N) (.reg m anyExit q .emp Fx.one)) :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab m (boundary N) (watch N q) (boundary N)) := by
  have d := Der.roInv (watched hq) trivial (small N) .emp Fx.one
  refine .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (.subEffectReg
    (.narrowReg (.conseq d (fun _ w hw => ⟨w, emp, ⟨trivial, hw⟩, rfl, join_emp w⟩)) (.arr ?_ (Fx.one_le _)))
    (Fx.le_both (Fx.le_refl _) (Fx.le_refl _)))
  rintro γ w ⟨p, _, ⟨_, hp⟩, rfl, hj⟩
  rwa [join_func hj (join_emp p)]

theorem inserted_type :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab .part (boundary N) (inserted N) (boundary N)) :=
  watch_type (.eqEffectReg (.sletReg use_type (relax (.forgetReg forward_total))) trip_eq (stop_type _))

end SSA.BaseInsertion.Proofs
