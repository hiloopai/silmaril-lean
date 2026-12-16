module

public import Silmaril.Proofs.SSA.BasePreservation.FoldLoop.Root
public import Silmaril.SSA.BasePreservation.ValueExpansion.Thms

/-! Reverse a whole pass of disjoint β contractions in embedded code.
First work on the regular proof of the reduct, including hidden parameters
and loop variants. Recover the original promises with the embedded equation. -/

public section
namespace SSA.BasePreservation.FoldLoop.Proofs
open Ref Nom SSA.Std BaseStructure Escape Conservativity.Sequential
open Silmaril.SSA.RestrictiveExits.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {p : sig.CTy} {m : Mode} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {P : Assn (model N) Γ} {ε : Fx}

local notation "D" => On (specs N) (HeapTypicality.effects N) Regular

private theorem at_reg {r s : RTm (model N) Γ l .reg} (c : RegBeta r s)
    {u : Reg sig Γ l} (e : embed (model N) u = r) (d : D (.reg m L s P ε)) :
    Proven (.reg m L r P ε) := by
  by_cases h : RootBeta.valueHead r
  · subst r
    exact (ValueExpansion.expand (.value c h) (toDer d)).1
  cases c <;> try exact (h trivial).elim
  exact (Expansion.expand_reg (mono d (fun _ a => a.1))).1

private theorem at_lab {s t : RTm (model N) Γ l (.lab k)} (c : LabBeta s t)
    (d : D (.lab m L t M)) : Proven (.lab m L s M) := by
  cases c with
  | fst _ y => exact (RootBeta.expand (.fst t y) (by trivial) (toDer d)).1
  | snd x _ => exact (RootBeta.expand (.snd x t) (by trivial) (toDer d)).1
  | slet => exact (Expansion.expand_lab (mono d (fun _ a => a.1))).1
  | fix => exact (fold (mono d (fun _ a => a.1))).1

private theorem at_arrow {A : sig.Ty} {r : RTm (model N) (A :: Γ) l .reg}
    {v : Tm sig .pure Γ A} {u : Reg sig Γ l} (e : embed (model N) u = .app (.lam r) v)
    {s : RTm (model N) Γ l .reg} (h : s = r.subst₁ v) (d : D (.reg m L s P ε)) :
    Proven (.reg m L (.app (.lam r) v) P ε) := by
  subst s
  have b : RootBeta.ValueStep (embed (model N) u) (r.subst₁ v) := e.symm ▸ .arrow r v
  rw [← e]
  exact (ValueExpansion.expand b (toDer d)).1

private def Back (s r : RTm (model N) Γ l p) : Prop :=
  ∃ u, embed (model N) u = r ∧ Contract r s

private theorem under {s r : RTm (model N) Γ l p} (c : Back s r) (A : sig.Ty) :
    Back (s.wk (A := A)) r.wk := by
  obtain ⟨u, rfl, b⟩ := c
  exact ⟨u.wk, embed_ren u _, b.wk A⟩

private theorem view {s r : RTm (model N) Γ l p} (c : Back s r) :
    ∃ u y, embed (model N) u = r ∧ s = y ∧ Contract r y := by
  obtain ⟨u, e, b⟩ := c
  exact ⟨u, s, e, rfl, b⟩

private def Targets : Site.J N → Prop
  | .reg m L r P ε => ∀ s, Back r s → Proven (.reg m L s P ε)
  | .lab m L t M => ∀ u, Back t u → Proven (.lab m L u M)
  | _ => True

private theorem targets {j : Site.J N} (d : D j) : Targets j := by
  have orig := d
  induction d
  all_goals try exact trivial
  case roInv => exact ((show Regular .roInv by assumption).1 rfl).elim
  case eqEffectReg => exact ((show Regular .eqEffectReg by assumption).2.1 rfl).elim
  case eqEffectLab => exact ((show Regular .eqEffectLab by assumption).2.2 rfl).elim
  all_goals intro u c
  case subLab sub ih => exact .subLab (ih (by assumption) _ c) sub
  case narrowLab sub ih => exact .narrowLab (ih (by assumption) _ c) sub
  case narrowReg sub ih => exact .narrowReg (ih (by assumption) _ c) sub
  case conseq sub ih => exact .conseq (ih (by assumption) _ c) sub
  case subEffectReg sub ih => exact .subEffectReg (ih (by assumption) _ c) sub
  case frameLab F ih => exact .frameLab (ih (by assumption) _ c) F
  case frameReg F ih => exact .frameReg (ih (by assumption) _ c) F
  case thenReg g ih => exact .thenReg (ih (by assumption) _ c) g
  case thenLab g ih => exact .thenLab (ih (by assumption) _ c) g
  case forgetReg ih => exact .forgetReg (ih (by assumption) _ c)
  case forgetLab ih => exact .forgetLab (ih (by assumption) _ c)
  case meet ih ih' => exact .meet (ih (by assumption) _ c) (ih' (by assumption) _ c)
  case or ih ih' => exact .or (ih (by assumption) _ c) (ih' (by assumption) _ c)
  case exReg ih => exact .exReg (ih (by assumption) _ (under c _))
  case exLab ih => exact .exLab (ih (by assumption) _ (under c _))
  case bot => exact .bot
  all_goals obtain ⟨v, y, e, h, b⟩ := view c
  all_goals clear c; cases b
  all_goals first | exact at_arrow e h orig | cases h
  all_goals try first
    | exact toDer orig
    | exact at_reg (by assumption) e orig
    | exact at_lab (by assumption) orig
  all_goals cases v <;> simp only [embed] at e <;> cases e
  case fst d ih _ c => exact .fst (ih d _ ⟨_, rfl, c⟩)
  case snd d ih _ c => exact .snd (ih d _ ⟨_, rfl, c⟩)
  case lam d ih _ c => exact .lam (ih d _ ⟨_, rfl, c⟩)
  case pair d e i j _ _ b c => exact .pair (i d _ ⟨_, rfl, b⟩) (j e _ ⟨_, rfl, c⟩)
  case fix d e i j _ _ b c => exact .fix (i d _ ⟨_, rfl, b⟩) (j e _ ⟨_, rfl, c⟩)
  case fixTotal ρ hρ wf d e i j _ _ b c =>
    exact .fixTotal ρ hρ wf (i d _ ⟨_, rfl, b⟩) (j e _ (under ⟨_, rfl, c⟩ _))
  case sletReg d e i j _ _ b c => exact .sletReg (i d _ ⟨_, rfl, b⟩) (j e _ ⟨_, rfl, c⟩)
  case sletLab d e i j _ _ b c => exact .sletLab (i d _ ⟨_, rfl, b⟩) (j e _ ⟨_, rfl, c⟩)
  case app d v hv ih _ c => exact .app (ih d _ ⟨_, rfl, c⟩) v hv
  case let_ d ih _ c => exact .let_ (ih d _ ⟨_, rfl, c⟩)
  case letpair d ih _ c => exact .letpair (ih d _ ⟨_, rfl, c⟩)
  case case d e i j _ _ b c => exact .case (i d _ ⟨_, rfl, b⟩) (j e _ ⟨_, rfl, c⟩)
  case op d ih _ c => exact .op _ _ (ih d _ ⟨_, rfl, c⟩)
  case opFresh hf d ih _ c => exact .opFresh _ _ hf (ih d _ ⟨_, rfl, c⟩)

theorem expand_reg {u : Reg sig Γ l} {r : RTm (model N) Γ l .reg}
    (c : Contract (embed (model N) u) r) (d : Proven (.reg m L r P ε)) :
    Proven (.reg m L (embed (model N) u) P ε) ∧ Proven (.eqReg L r (embed (model N) u) P) := by
  obtain ⟨_, eq, rfl⟩ := c.reflect
  have a := targets (mono (Tightening.regular_reg d) fun _ h => h.1) _ ⟨_, rfl, c⟩
  obtain ⟨e, h⟩ := rewrite_reg eq.symm d a
  exact ⟨h, e⟩

theorem expand_lab {u : Lbl sig Γ l k} {t : RTm (model N) Γ l (.lab k)}
    (c : Contract (embed (model N) u) t) (d : Proven (.lab m L t M)) :
    Proven (.lab m L (embed (model N) u) M) ∧ Proven (.eqLab L t (embed (model N) u) M) := by
  obtain ⟨v, eq, rfl⟩ := c.reflect
  have a := targets (mono (Tightening.regular_lab d) fun _ h => h.1) _ ⟨_, rfl, c⟩
  have e := lift_heap eq.symm (show Typed (specs N) (HeapTypicality.effects N) m L v M from d)
  exact ⟨relabel e (LTyR.set_set _ _ _) d a, e⟩

end SSA.BasePreservation.FoldLoop.Proofs
