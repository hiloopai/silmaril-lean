module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Borrow

/-!
# Carry the assertion through the observation by read-only invariance

Only unit variables are added when moving the closed producer under the observation.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref SepAlg BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

noncomputable def effectSubst (N : Type) [DecidableEq N] [Infinite N] :
    EffectSubst (effects N) where
  map _ a := a
  map_id _ := rfl
  map_comp _ _ _ := rfl
  of_wk _ := rfl
  wk _ _ := rfl
  fx _ _ := rfl
  le_subst _ := fun h => h
  act _ _ _ := rfl
  seq _ _ _ := rfl
  join _ _ _ := rfl
  one _ := rfl
  inhale _ := rfl
  exhale _ := rfl
  observe _ := rfl
  new _ := rfl
  par _ := rfl

/-- Frame the empty input at an exit accepting any heap. -/
theorem any_frame {m : Mode} {q : RTm (model N) Γ finish .reg} {ε : Fx}
    (d : Der (specs N) (effects N) (.reg m anyExit q .emp ε)) :
    Der (specs N) (effects N) (.reg m anyExit q .top ε) :=
  .narrowReg (.conseq (.frameReg d .top) (fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩))
    (.arr (fun _ _ _ => trivial) (Fx.le_refl _))

private theorem unit_support (u : (model N).ty .unit) : supp (𝔸 := N) u = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => Subsingleton.elim _ _))

variable {m : Mode} {q : RTm (model N) [] finish .reg}

private theorem watched (hq : Der (specs N) (effects N) (.reg m anyExit q .emp Fx.one)) :
    Der (specs N) (effects N)
      (.reg m (anyExit (Γ := [.unit])) (.observe .unit .top q.wk.wk) .top Fx.one) := by
  have d := weaken_nameFree (effectSubst N) (weaken_nameFree (effectSubst N) (any_frame hq) .unit unit_support)
    .unit unit_support
  refine .subEffectReg (.conseq (.observe (𝓔 := effects N) (ε := Fx.one)
    (F := .emp) .unit (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (.conseq d (fun _ _ _ => trivial))) (fun _ w _ => ⟨w, emp, trivial, rfl, join_emp w⟩)) ?_
  exact Fx.le_both (Fx.le_refl _) (Fx.le_refl _)

theorem watch_type (hq : Der (specs N) (effects N) (.reg m anyExit q .emp Fx.one)) :
    Der (specs N) (effects N)
      (.lab m (boundary N) (watch N q) (boundary N)) := by
  have d := Der.roInv (watched hq) trivial (small N) .emp Fx.one
  refine .lam (𝓔 := effects N) (ε := Fx.one) (.subEffectReg
    (.narrowReg (.conseq d (fun _ w hw => ⟨w, emp, ⟨trivial, hw⟩, rfl, join_emp w⟩)) (.arr ?_ (Fx.one_le _)))
    (Fx.le_both (Fx.le_refl _) (Fx.le_refl _)))
  rintro γ w ⟨p, _, ⟨_, hp⟩, rfl, hj⟩
  rwa [join_func hj (join_emp p)]

theorem inserted_type :
    Der (specs N) (effects N) (.lab .part (boundary N) (inserted N) (boundary N)) :=
  watch_type trip_type

end SSA.BaseInsertion.Signature.Proofs
