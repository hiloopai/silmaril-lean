module

public import Silmaril.Proofs.SSA.BasePreservation.AllocationKeys.Code
public import Silmaril.Proofs.SSA.BasePreservation.AllocationKeys.Observations
public import Silmaril.Proofs.SSA.BasePreservation.AllocationKeys.Names

/-! Reconstruct a total typing of the unchanged code. The grade is
independent of the original proof. No hypothesis on its equality
premises, effect donors or loop variants is needed. -/

public section
namespace SSA.BasePreservation.AllocationKeys.Proofs
open Ref SSA.Std Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
local notation "E" => HeapTypicality.effects N

private def Replay : Site.J N → Prop
  | .reg m L r P _ => m = .tot → ∀ b (g : Keys N _), Check b r →
      Proven (.reg .tot (g.lab b L) r (g.cut P) (grade b))
  | .lab m L t M => m = .tot → ∀ b (g : Keys N _), Check b t →
      Proven (.lab .tot (g.lab b L) t (g.lab b M))
  | .eqReg .. | .eqLab .. => True

private theorem prod {k} {b : Bool} {g : Keys N Γ} (X : LTyR (model N) Γ l) (Y : LTyR (model N) Γ k) :
    g.lab b (.prod X Y) = .prod (g.lab b X) (g.lab b Y) := rfl

private theorem play {j : Site.J N} (d : Proven j) : Replay j := by
  induction d with
  | eqEffectReg _ _ _ a _ _ | subEffectReg _ _ a => exact a
  | eqEffectLab _ he _ _ a _ _ =>
    intro m b g h
    have same := congrArg (g.lab b) he
    simp only [Keys.set] at same
    exact same ▸ a m b g h
  | thenReg _ _ a | thenLab _ _ a => simpa only [Replay, Keys.seq] using a
  | roInv d hr G F δ _ => rintro rfl b g _; exact g.invariant b G F d hr δ
  | subLab _ e a => exact fun m b g h => .subLab (a m b g h) (g.mono b e)
  | narrowLab _ e a => exact fun m b g h => .narrowLab (a m b g h) (g.mono b e)
  | narrowReg _ e a => exact fun m b g h => .narrowReg (a m b g h) (g.mono b e)
  | conseq _ e a => exact fun m b g h => .conseq (a m b g h) (fun _ _ k => ⟨e _ k.1, k.2⟩)
  | meet _ _ a c => intro m b g h; rw [g.meet]; exact .meet (a m b g h) (c m b g h)
  | or _ _ a c => intro m b g h; rw [g.either]; exact .or (a m b g h) (c m b g h)
  | frameReg _ F a => intro m b g h; rw [g.frame, g.star]; exact .frameReg (a m b g h) (g.cut F)
  | frameLab _ F a => intro m b g h; rw [g.frame, g.frame]; exact .frameLab (a m b g h) (g.cut F)
  | stoup => exact fun _ _ _ _ => .stoup
  | top => exact fun _ _ _ _ => .top
  | fst _ a => exact fun m b g h => .fst (a m b g h)
  | snd _ a => exact fun m b g h => .snd (a m b g h)
  | pair _ _ a c => exact fun m b g h => .pair (a m b g h.1) (c m b g h.2)
  | sletReg _ _ a c => exact fun m b g h => .sletReg (a m b g h.1) (c m b g h.2)
  | sletLab _ _ a c => exact fun m b g h => .sletLab (a m b g h.1) (c m b g h.2)
  | exLab _ a =>
    intro m b g h
    have u := a m b g.wk (weakened h _)
    rw [g.under] at u
    exact .subLab (.exLab u) (g.ex b _)
  | exReg _ a =>
    intro m b g h
    have u := a m b g.wk (weakened h _)
    rw [g.under] at u
    exact .conseq (.exReg u) (fun _ _ ⟨⟨v, hv⟩, k⟩ => ⟨v, hv, k⟩)
  | fixTotal ρ he wf _ _ a c =>
    intro _ b g h
    have u := c rfl b g.wk (weakened h.2 _)
    rw [prod, g.under] at u
    refine .subLab (.fixTotal ρ he wf (a rfl b g h.1) ?_) (g.ex b _)
    exact .narrowLab u (.prod (.refl _) (g.lower b _ ρ he))
  | lam _ a =>
    intro m b g h
    have k := a m b g.wk h
    rw [g.under] at k
    exact .lam (𝓔 := E) (ε := grade b) k
  | app _ v _ a => exact fun m b g h => .app (a m b g h) v (Fx.le_refl _)
  | bot => exact fun _ _ _ _ => .subEffectReg (.conseq .bot (fun _ _ h => h.1)) (Fx.one_le _)
  | abort v => exact fun _ _ _ _ => .subEffectReg (.abort v) (Fx.one_le _)
  | let_ _ a =>
    intro m b g h
    have k := a m b g.wk h
    rw [g.under] at k
    exact .let_ (.conseq k (fun _ _ z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩))
  | letpair _ a =>
    intro m b g h
    have k := a m b g.wk.wk h
    rw [g.wk.under, g.under] at k
    exact .letpair (.conseq k (fun _ _ z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩))
  | case _ _ a c =>
    intro m b g h
    have x := a m b g.wk h.1
    have y := c m b g.wk h.2
    rw [g.under] at x y
    refine .subEffectReg (.case (𝓔 := E) (ε := grade b) (ε' := grade b) (.conseq x ?_) (.conseq y ?_))
      ⟨fun k => ⟨k, k⟩, fun k => ⟨k, k⟩, fun k => ⟨k, k⟩⟩
    all_goals exact fun _ _ z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
  | op v e _ a => exact fun m b g h => g.action v e _ h.1 (a m b g.wk h.2)
  | opFresh v e hf _ a => exact fun m b g h => g.freshAction v e _ h.1 hf (a m b g.wk h.2)
  | observe e hf _ a =>
    rintro m b g (h | ⟨k, h⟩)
    · exact g.staged b _ e hf (a m true Keys.empty h)
    · exact g.observe b _ e hf k (a m b g.wk h)
  | exhale e hd _ a => rintro m b g ⟨rfl, h⟩; exact g.exhale e hd (a m false g.wk h)
  | new _ a => rintro m b g ⟨rfl, h⟩; exact g.generate (a m false g.wk h)
  | inhaleTotal _ _ a =>
    rintro _ b g ⟨rfl, rfl, rfl, h⟩
    exact g.inhale (a rfl false g.wk h)
  | refillTotal e hd _ _ a =>
    rintro _ b g ⟨rfl, _, rfl, rfl, h⟩
    exact g.exhale e hd (g.paired (a rfl false g.wk.wk h))
  | newInhaleTotal _ _ a =>
    rintro _ b g ⟨rfl, _, rfl, rfl, h⟩
    exact g.generate (g.paired (a rfl false g.wk.wk h))
  | fix | forgetReg | forgetLab | par | inhale => intro e; cases e
  | _ => exact trivial

theorem total {L : LTyR (model N) Γ l} {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {ε : Fx}
    (d : Proven (.reg .tot L r P ε)) (g : Keys N Γ) (h : Check false r) :
    Proven (.reg .tot (g.lab false L) r (g.cut P) (grade false)) :=
  play d rfl false g h

end SSA.BasePreservation.AllocationKeys.Proofs
