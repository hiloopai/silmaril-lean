module

public import Silmaril.Proofs.SSA.BasePreservation.BindBeta.Rename

/-! Adapt the base value contraction argument. The inverse pass needs
only injective renaming under existential witnesses. -/

public section

namespace SSA.BasePreservation.BindBeta.Proofs

open Ref Nom SSA.Std BaseStructure Escape RootBeta

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r s : RTm (model N) Γ l .reg}
  {μ : Mode} {ε : Fx} {A : sig.Ty}

theorem reverse (h : ThroughPar r s) : InParallel s r := by
  induction h with
  | same => exact .same _
  | insert b => exact .step (step b)
  | par _ _ _ ih ik it => exact .par ih ik it

private theorem lift {ρ : Ren Γ Δ} (hi : ∀ X, Function.Injective (@ρ X)) :
    ∀ X, Function.Injective (fun x : Var (A :: Γ) X => ρ.lift x) := by
  intro X x y e
  cases x <;> cases y
  · rfl
  · cases e
  · cases e
  · exact congrArg Var.s (hi _ (Var.s.inj e))

theorem renameAll (h : ThroughPar r s) (ρ : Ren Γ Δ) (hi : ∀ X, Function.Injective (@ρ X)) :
    ThroughPar (r.ren ρ) (s.ren ρ) := by
  induction h generalizing Δ with
  | same => exact .same _
  | insert b => exact .insert (rename b ρ hi)
  | par _ _ _ ih ik it => exact .par (ih ρ hi) (ik ρ hi) (it ρ.lift.lift (lift (lift hi)))

private theorem thread (h : ThroughPar r s) (hr : r.Thr) : s.Thr := by
  intro γ
  rw [(reverse h).tree γ]
  exact hr γ

private def Moves : Site.J N → Prop
  | .reg μ L r P ε => ∀ s, ThroughPar r s → Proven (.reg μ L s P ε)
  | _ => True

private theorem moves {j : Site.J N} (d : Proven j) : Moves j := by
  have orig := d
  induction d
  all_goals try exact trivial
  all_goals intro s c
  case conseq d h ih => exact .conseq (ih d s c) h
  case narrowReg d h ih => exact .narrowReg (ih d s c) h
  case subEffectReg d h ih => exact .subEffectReg (ih d s c) h
  case or d e ih ik => exact .or (ih d s c) (ik e s c)
  case exReg d ih => exact .exReg (ih d _ (renameAll c Ren.wk (fun _ _ _ e => Var.s.inj e)))
  case bot => exact .bot
  case frameReg d F ih => exact .frameReg (ih d s c) F
  case thenReg d δ ih => exact .thenReg (ih d s c) δ
  case roInv d hr G F δ ih => exact .roInv (ih d s c) hr G F δ
  case forgetReg d ih => exact .forgetReg (ih d s c)
  case eqEffectReg P _ _ _ _ d _ _ ih _ _ =>
    cases c with
    | same => exact orig
    | insert a => exact retype a orig
    | par x y t =>
      by_cases hp : ∃ γ w, w ∈ P.sat γ
      · rw [(Parallel.head_grade orig hp).2]
        exact .subEffectReg (ih d _ (.par x y t)) (Fx.le_none _)
      · exact .subEffectReg (.conseq .bot (fun γ w hw => hp ⟨γ, w, hw⟩)) (Fx.one_le _)
  all_goals cases c
  all_goals try exact orig
  case par.par dx dy tx ty dt ix iy it _ _ _ x y t =>
    exact .par (ix dx _ x) (iy dy _ y) (thread x tx) (thread y ty) (it dt _ t)
  all_goals rename_i a
  all_goals exact retype a orig

theorem par_iff (h : ThroughPar r s) : Proven (.reg μ L r P ε) ↔ Proven (.reg μ L s P ε) :=
  ⟨fun d => moves d _ h, (reverse h).retype⟩

end SSA.BasePreservation.BindBeta.Proofs
