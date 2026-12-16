module

public import Silmaril.Proofs.SSA.BasePreservation.LoopNaturality.Failures
import Silmaril.Proofs.SSA.BasePreservation.Invariant.Probe

/-! Retract a projected round at an application. On a heap with a run
to the empty heap, a nonempty external frame and a read-only invariant
are both impossible. Use the actual input assertion, also under disjunction
and existential witnesses. -/

public section

namespace SSA.BasePreservation.LoopNaturality.Proofs

open Nom Ref SSA.Std BaseStructure Escape SepAlg
open Invariant.Proofs (Drains sound no_frame not_ro)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l j i : sig.LTy}
  {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {m : Mode} {ε : Fx} {A : sig.Ty}

private inductive Drop : RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | call {j i : sig.LTy} {A : sig.Ty} (s : RTm (model N) Γ l (.lab j))
      (t : RTm (model N) Γ (.prod j (.arr A)) (.lab (.arr A)))
      (u : RTm (model N) Γ (.prod j (.arr A)) (.lab i)) (v : Tm sig .pure Γ A) :
      Drop (.app (.fix s (.fst (.pair t u))) v) (.app (.fix s t) v)

private theorem weaken_drop {r s : RTm (model N) Γ l .reg} (h : Drop r s) :
    Drop (r.wk (A := A)) s.wk := by
  cases h
  exact .call _ _ _ _

private def Calls : Site.J N → Prop
  | .reg m L r P _ => ∀ s, Drop r s → ∀ Q : Assn _ _, Q.Entails P →
      (∀ γ w, w ∈ Q.sat γ → Drains (r.den γ) w) → Proven (.reg m L s Q Fx.none)
  | _ => True

private theorem calls {z : Site.J N} (h : Proven z) : Calls z := by
  induction h
  all_goals try exact trivial
  all_goals intro s c Q hq hw
  case app a _ _ _ =>
    cases c
    exact .conseq (.app (drop a) _ (Fx.le_none _)) hq
  case conseq he ih => exact ih _ c Q (fun γ w h => he γ (hq γ h)) hw
  case narrowReg he ih => exact .narrowReg (ih _ c Q hq hw) he
  case subEffectReg ih | eqEffectReg ih _ _ => exact ih _ c Q hq hw
  case thenReg δ ih => exact .subEffectReg (.thenReg (ih _ c Q hq hw) δ) (Fx.le_none _)
  case forgetReg ih => exact .forgetReg (ih _ c Q hq hw)
  case bot => exact .subEffectReg (.conseq .bot hq) (Fx.le_none _)
  case or P R _ _ _ _ ih ik =>
    have a := ih _ c (Q.and P) (fun _ _ h => h.2) (fun γ w h => hw γ w h.1)
    have b := ik _ c (Q.and R) (fun _ _ h => h.2) (fun γ w h => hw γ w h.1)
    exact .conseq (.or a b) (fun γ w h => (hq γ h).imp (fun x => ⟨h, x⟩) (fun x => ⟨h, x⟩))
  case exReg P _ _ _ ih =>
    have a := ih _ (weaken_drop c) (Q.wk.and P) (fun _ _ h => h.2) (by
      rintro ⟨γ, a⟩ w h
      rw [RTm.den_wk]
      exact hw γ w h.1)
    refine .conseq (.exReg a) ?_
    intro γ w h
    obtain ⟨v, hv⟩ := hq γ h
    exact ⟨v, h, hv⟩
  case frameReg P _ _ a F ih =>
    have d := ih _ c (Q.and P) (fun _ _ h => h.2) (fun γ w h => hw γ w h.1)
    refine .conseq (.frameReg d F) ?_
    intro γ w h
    obtain ⟨p, q, hp, hf, hj⟩ := hq γ h
    obtain rfl := no_frame (sound a γ).triple hp hj (hw γ w h)
    obtain rfl := join_func hj (join_emp p)
    exact ⟨_, _, ⟨h, hp⟩, hf, hj⟩
  case roInv a ro _ _ _ _ =>
    refine .subEffectReg (.conseq .bot ?_) (Fx.one_le _)
    intro γ w h
    obtain ⟨p, q, ⟨hp, _⟩, _, hj⟩ := hq γ h
    exact not_ro (hw γ w h) (((sound a γ).2 .ro ro).1 p hp q w hj)
  all_goals cases c

theorem drop_call {s : RTm (model N) Γ l (.lab j)}
    {t : RTm (model N) Γ (.prod j (.arr A)) (.lab (.arr A))} {u : RTm (model N) Γ (.prod j (.arr A)) (.lab i)}
    {v : Tm sig .pure Γ A}
    (d : Proven (.reg m L (.app (.fix s (.fst (.pair t u))) v) P ε))
    (h : ∀ γ w, w ∈ P.sat γ → w ≠ emp ∧
      ∃ B x, (model N).M.Exits ((RTm.app (.fix s (.fst (.pair t u))) v).den γ) w B x emp) :
    Proven (.reg m L (.app (.fix s t) v) P Fx.none) :=
  calls d _ (.call s t u v) P (fun _ _ a => a) h

end SSA.BasePreservation.LoopNaturality.Proofs
