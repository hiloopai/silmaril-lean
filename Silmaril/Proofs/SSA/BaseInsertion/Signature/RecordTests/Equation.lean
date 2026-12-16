module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Aimed
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Watch

/-!
# The equation and both endpoint typings in the full calculus

Use Neel Krishnaswami's replacement rule on the two producers in
the original context. The only weakening of the equation adds unit.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.RecordTests.Proofs

open Ref Nom SepAlg BaseStructure BaseRuleRepair

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}

private abbrev U : LTyR (model N) Γ finish := .arr .unit .top .none
private abbrev A : LTyR (model N) Γ (.arr loc) := .arr loc .top .none

private theorem claim_type (R : Assn (model N) (.unit :: Γ)) :
    Der (specs N) (effects N)
      (.reg .part U (.inhale .unit R (.app .stoup .unit)) .top Fx.none) :=
  .subEffectReg (.inhale (𝓔 := effects N) (ε := Fx.none)
    (.conseq (.app .stoup .unit (Fx.le_refl _)) (fun _ _ _ => trivial))) (Fx.le_none _)

private theorem start (s : Source) :
    Der (specs N) (effects N)
      (.reg .part (U (Γ := Γ)) (.slet (.lam claim) (draw s)) .emp Fx.none) := by
  obtain ⟨ε, _, d⟩ := draw_type (N := N) (Γ := Γ) s
  refine .sletReg (M := A) (.lam (𝓔 := effects N) (ε := Fx.none) (claim_type _)) ?_
  refine .subEffectReg (.forgetReg (.narrowReg (d.thenReg Fx.none) (.arr (fun _ _ _ => trivial) ?_)))
    (Fx.le_none _)
  exact ⟨fun g => g.2, fun g => g.2, fun g => g.2⟩

private abbrev stated : RTm (model N) Γ finish .reg :=
  .exhale .unit .emp (.new (.inhale loc (result.ren Ren.wk.lift.lift)
    ((claim.ren Ren.wk.lift).ren Ren.wk.lift)))

private theorem statement (s : Source) :
    Der (specs N) (effects N)
      (.eqReg (U (Γ := Γ)) (.slet (.lam claim) (draw s)) stated .emp) := by
  have hs : Der (specs N) (effects N) (.reg .part (U (Γ := Γ)) stated (.star .emp .emp)
      (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.none)))) := by
    refine .exhale (𝓔 := effects N) (ε := Fx.detNb.both (Fx.none.both Fx.none)) .unit ?_ ?_
    · rintro γ w w₁ p₁ w₂ p₂ a b h₁ h₂ rfl rfl
      exact ⟨rfl, join_cancel h₁ h₂⟩
    · exact .new (𝓔 := effects N) (ε := Fx.none.both Fx.none)
        (.inhale (𝓔 := effects N) (ε := Fx.none) (.conseq (claim_type _) (fun _ _ _ => trivial)))
  obtain ⟨ε, hn, d⟩ := draw_type (N := N) (Γ := Γ) s
  have e := Der.replace (F := .emp) (Q := result) claim d hn
    (fun _ _ ha _ hb => ha.trans hb.symm)
    ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm, fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩
    (fun a => ⟨a, rfl⟩) (ε := Fx.none) (by rw [Std.star_emp]; exact start s) hs
  rwa [Std.star_emp] at e

private theorem all_input : (Assn.top (I := model N) (Γ := Γ)).Entails (.star .emp .top) :=
  fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩

private theorem all_exit : SubD (U (Γ := Γ) (N := N)) (U.star .top) :=
  .arr (fun _ _ _ => trivial) (Fx.le_refl _)

private theorem unit_support (u : (model N).ty .unit) : supp (𝔸 := N) u = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => Subsingleton.elim _ _))

private theorem suspend_type {r : RTm (model N) Γ finish .reg}
    (d : Der (specs N) (effects N) (.reg .part U r .emp Fx.none)) :
    Der (specs N) (effects N) (.lab .part U (.lam r.wk) U) := by
  have h := Der.narrowReg ((d.frameReg .top).conseq all_input) all_exit
  exact .lam (𝓔 := effects N) (ε := Fx.none)
    (weaken_nameFree (Signature.Proofs.effectSubst N) h .unit unit_support)

private theorem mark_type (s : Source) :
    Der (specs N) (effects N) (.lab .part (U (Γ := Γ)) (mark s) U) :=
  suspend_type (start s)

private theorem external_mark_type (s : Source) :
    Der (specs N) (effects N) (.lab .part U (external (mark (Γ := Γ) s)) U) := by
  unfold mark
  rw [suspend]
  refine suspend_type (.sletReg (M := A) ?_ (external_draw s))
  exact .lam (𝓔 := effects N) (ε := Fx.none) (claim_type _)

private theorem mark_eq :
    Der (specs N) (effects N) (.eqLab (U (Γ := Γ)) (mark .opaque) (mark .direct) U) := by
  have eq := (statement (N := N) (Γ := Γ) .opaque).transReg (statement .direct).symmReg
  have h := Der.narrowEq ((eq.frameEq .top).conseqEq all_input) all_exit
  exact .congLam (weaken_nameFree (Signature.Proofs.effectSubst N) h .unit unit_support)

private theorem call_type (M : LTyR (model N) Γ k) :
    Der (specs N) (effects N) (.lab .part U (call k) (M.set .none)) := by
  induction M with
  | arr =>
    exact .lam (𝓔 := effects N) (ε := Fx.none)
      (.conseq (.app .stoup .unit (Fx.le_refl _)) (fun _ _ _ => trivial))
  | prod _ _ a b => exact .pair a b
  | top => exact .top

private theorem external_call :
    external (call (N := N) (Γ := Γ) k) = call k := by
  induction k with
  | arr => rfl
  | prod a b ha hb => exact congrArg₂ RTm.pair ha hb
  | top => rfl

theorem external_type (s : Source) (L : LTyR (model N) (loc :: Γ) l)
    (M : LTyR (model N) (loc :: Γ) k) :
    Der (specs N) (effects N) (.lab .part L (external (test s)) (M.set .none)) := by
  have loop : Der (specs N) (effects N) (.lab .part L (.fix .stoup (.snd .stoup)) U) :=
    .fix .stoup (.snd .stoup)
  refine .sletLab loop (.sletLab (external_mark_type s) (.sletLab (external_mark_type s) ?_))
  change Der (specs N) (effects N) (.lab .part U (external (call k)) (M.set .none))
  rw [external_call]
  exact call_type M

theorem test_eq (L : LTyR (model N) Γ l) (M : LTyR (model N) Γ k) :
    TypedEquation (specs N) (effects N) L (test .opaque) (test .direct) M := by
  have loop : Der (specs N) (effects N) (.lab .part L (.fix .stoup (.snd .stoup)) U) :=
    .fix .stoup (.snd .stoup)
  have typed (s : Source) : Der (specs N) (effects N) (.lab .part L (test s) (M.set .none)) :=
    .sletLab loop (.sletLab (mark_type s) (.sletLab (mark_type s) (call_type M)))
  exact ⟨typed _, typed _, .effEqLab
    (.congSletLab loop.reflLab (.congSletLab mark_eq (.congSletLab mark_eq (call_type M).reflLab)))
    rfl (M.set_set .none .none)⟩

end SSA.BaseInsertion.Signature.RecordTests.Proofs
