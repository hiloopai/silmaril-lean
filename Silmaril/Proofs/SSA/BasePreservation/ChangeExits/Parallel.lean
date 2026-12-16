module

public import Silmaril.Proofs.SSA.BasePreservation.ChangeExits.Context

/-! A parallel node has no base congruence rule. Transport only its typing.
The two side conditions concern the edited threads, never the join. -/

public section

namespace SSA.BasePreservation.ChangeExits.Proofs
open Nom Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A B : sig.Ty}
  {μ : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}
  {x x' : RTm (model N) Γ (.arr A) .reg} {y y' : RTm (model N) Γ (.arr B) .reg}
  {r r' : RTm (model N) (B :: A :: Γ) l .reg}

private theorem carry (C : sig.Ty) (h : x.Thr → x'.Thr) (ht : (x.wk (A := C)).Thr) :
    (x'.wk (A := C)).Thr := by
  rintro ⟨γ, c⟩
  rw [RTm.den_wk]
  apply h
  intro δ
  rw [← RTm.den_wk x δ c]
  exact ht (δ, c)

private def Moves : Site.J N → Prop
  | .reg m X s Q e => ∀ {A B} x y r x' y' r', s = .par (A := A) (B := B) x y r →
      Edit x x' → Edit y y' → Edit r r' → (x.Thr → x'.Thr) → (y.Thr → y'.Thr) →
      Proven (.reg m X (.par x' y' r') Q e)
  | _ => True

private theorem moves {j : Site.J N} (d : Proven j) : Moves j := by
  have orig := d
  induction d
  all_goals try exact trivial
  all_goals intro A B x y r u v s h a b c f g
  case conseq d hp i => exact .conseq (i d _ _ _ _ _ _ h a b c f g) hp
  case narrowReg d hp i => exact .narrowReg (i d _ _ _ _ _ _ h a b c f g) hp
  case subEffectReg d hp i => exact .subEffectReg (i d _ _ _ _ _ _ h a b c f g) hp
  case or d e i k => exact .or (i d _ _ _ _ _ _ h a b c f g) (k e _ _ _ _ _ _ h a b c f g)
  case exReg C _ _ _ d i =>
    cases h
    apply Der.exReg
    rw [wk_eq_subst] at d i ⊢
    refine i d _ _ _ _ _ _ rfl (edit_subst a _) (edit_subst b _) (edit_subst c _) ?_ ?_
    · simpa only [← wk_eq_subst] using carry C f
    · simpa only [← wk_eq_subst] using carry C g
  case bot => exact .bot
  case frameReg d F i => exact .frameReg (i d _ _ _ _ _ _ h a b c f g) F
  case thenReg d δ i => exact .thenReg (i d _ _ _ _ _ _ h a b c f g) δ
  case roInv d hr G F δ i => exact .roInv (i d _ _ _ _ _ _ h a b c f g) hr G F δ
  case forgetReg d i => exact .forgetReg (i d _ _ _ _ _ _ h a b c f g)
  case eqEffectReg P _ _ _ _ d _ _ i _ _ =>
    cases h
    by_cases hp : ∃ γ w, w ∈ P.sat γ
    · rw [(Parallel.head_grade orig hp).2]
      exact .subEffectReg (i d _ _ _ _ _ _ rfl a b c f g) (Fx.le_none _)
    · exact .subEffectReg (.conseq .bot (fun γ w hw => hp ⟨γ, w, hw⟩)) (Fx.one_le _)
  case par dx dy tx ty dt _ _ _ =>
    cases h
    exact .par (apply_edit a dx).1 (apply_edit b dy).1 (f tx) (g ty) (apply_edit c dt).1
  all_goals cases h

theorem parallel (u : Edit x x') (v : Edit y y') (w : Edit r r') (hx : x.Thr → x'.Thr) (hy : y.Thr → y'.Thr)
    (d : Proven (.reg μ L (.par x y r) P ε)) : Proven (.reg μ L (.par x' y' r') P ε) :=
  moves d _ _ _ _ _ _ rfl u v w hx hy

end SSA.BasePreservation.ChangeExits.Proofs
