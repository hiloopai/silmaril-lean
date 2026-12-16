module

public import Silmaril.SSA.BasePreservation.Expansion.Defs
import Silmaril.Proofs.SSA.BasePreservation.Expansion.Factor

/-! Transport contextual stoup expansions through ghost binders and regular typings. -/

public section

namespace SSA.BasePreservation.Expansion.Proofs

open Nom Ref BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W} {Γ Δ : Ctx S} {l : S.LTy} {X : S.CTy}

variable {μ : Mode}

theorem reverse_contract {r s : RTm I Γ l X} (e : Extract μ r s) : Contract s r := by
  induction e with
  | bind t b h =>
    subst_vars
    cases ‹S.CTy›
    · exact .lab (.slet t b)
    · exact .reg (.slet t b)
  | same => exact .same _
  | exhale _ _ _ ih => exact .exhale _ ih
  | new _ _ ih => exact .new ih
  | _ => rule_by_tag SSA.BasePreservation.Contract <;> assumption

private theorem starts_subst (r : RTm I Γ l X) (σ : Subst Γ Δ) :
    startsInhale (r.subst σ) ↔ startsInhale r := by cases r <;> rfl

private theorem adjacent_subst {r s : RTm I Γ l .reg} (g : Adjacent μ r s) (σ : Subst Γ Δ) :
    Adjacent μ (r.subst σ) (s.subst σ) := by
  simpa only [Adjacent, starts_subst] using g

theorem extract_subst {r s : RTm I Γ l X} (c : Extract μ r s) (σ : Subst Γ Δ) :
    Extract μ (r.subst σ) (s.subst σ) := by
  induction c generalizing Δ with
  | same => exact .same _
  | bind t b e => exact .bind _ _ (by rw [← ssubst_subst, e])
  | fst _ ih => exact .fst (ih _)
  | snd _ ih => exact .snd (ih _)
  | pair _ _ ih ih' => exact .pair (ih _) (ih' _)
  | lam _ ih => exact .lam (ih _)
  | fix _ _ ih ih' => exact .fix (ih _) (ih' _)
  | slet _ _ ih ih' => exact .slet (ih _) (ih' _)
  | app _ _ ih => exact .app _ (ih _)
  | let_ _ _ ih => exact .let_ _ (ih _)
  | letpair _ _ ih => exact .letpair _ (ih _)
  | case _ _ _ ih ih' => exact .case _ (ih _) (ih' _)
  | op _ _ _ ih => exact .op _ _ (ih _)
  | inhale _ _ ih => exact .inhale _ (ih _)
  | exhale _ g _ ih => exact .exhale _ (adjacent_subst g _) (ih _)
  | observe _ _ ih => exact .observe _ (ih _)
  | new g _ ih => exact .new (adjacent_subst g _) (ih _)
  | par _ _ _ ih => exact .par _ _ (ih _)

theorem extract_wk {r s : RTm I Γ l X} (c : Extract μ r s) (A : S.Ty) :
    Extract μ (r.wk (A := A)) s.wk := by
  rw [wk_eq_subst, wk_eq_subst]
  exact extract_subst c _

open SSA.Std
local macro "ok" : term => `(by unfold Regular; decide)

variable {G : Specs (model N)} {C : Ctx sig} {u v : sig.LTy} {L : LTyR (model N) C u}
  {P : Assn (model N) C} {ε : Fx} {m : Mode}

private theorem at_reg {r : RTm (model N) C u .reg} {b : RTm (model N) C v .reg}
    {t : RTm (model N) C u (.lab v)} (hm : Mode.Below μ m)
    (d : On G (HeapTypicality.effects N) Regular (.reg m L r P ε)) (eq : b.ssubst t = r) :
    Der G (HeapTypicality.effects N) (.reg μ L (.slet t b) P ε) := by
  subst r
  exact toMode_reg (expand_reg (mono d (fun _ h => h.1))).1 hm

private theorem at_lab {z : sig.LTy} {s : RTm (model N) C u (.lab z)} {b : RTm (model N) C v (.lab z)}
    {M : LTyR (model N) C z} {t : RTm (model N) C u (.lab v)} (hm : Mode.Below μ m)
    (d : On G (HeapTypicality.effects N) Regular (.lab m L s M)) (eq : b.ssubst t = s) :
    Der G (HeapTypicality.effects N) (.lab μ L (.slet t b) M) := by
  subst s
  exact toMode_lab (expand_lab (mono d (fun _ h => h.1))).1 hm

private theorem partial_mode (hm : Mode.Below μ .part) : μ = .part := by
  cases μ
  · rfl
  · cases hm rfl

private def Targets (G : Specs (model N)) (μ : Mode) : Judg (model N) (HeapTypicality.effects N) → Prop
  | .reg m L r P ε => Mode.Below μ m → ∀ s, Extract μ r s → Der G (HeapTypicality.effects N) (.reg μ L s P ε)
  | .lab m L t M => Mode.Below μ m → ∀ u, Extract μ t u → Der G (HeapTypicality.effects N) (.lab μ L u M)
  | _ => True

private theorem targets {j : Judg (model N) (HeapTypicality.effects N)}
    (d : On G (HeapTypicality.effects N) Regular j) : Targets G μ j := by
  have orig := d
  induction d
  all_goals try exact trivial
  case roInv => exact ((show Regular .roInv by assumption).1 rfl).elim
  case eqEffectReg => exact ((show Regular .eqEffectReg by assumption).2.1 rfl).elim
  case eqEffectLab => exact ((show Regular .eqEffectLab by assumption).2.2 rfl).elim
  all_goals intro hm w c
  case subLab sub ih => exact .subLab (ih (by assumption) hm _ c) sub
  case narrowLab sub ih => exact .narrowLab (ih (by assumption) hm _ c) sub
  case narrowReg sub ih => exact .narrowReg (ih (by assumption) hm _ c) sub
  case conseq sub ih => exact .conseq (ih (by assumption) hm _ c) sub
  case subEffectReg sub ih => exact .subEffectReg (ih (by assumption) hm _ c) sub
  case frameLab F ih => exact .frameLab (ih (by assumption) hm _ c) F
  case frameReg F ih => exact .frameReg (ih (by assumption) hm _ c) F
  case thenReg g ih => exact .thenReg (ih (by assumption) hm _ c) g
  case thenLab g ih => exact .thenLab (ih (by assumption) hm _ c) g
  case forgetReg ih => exact ih (by assumption) (fun _ => rfl) _ c
  case forgetLab ih => exact ih (by assumption) (fun _ => rfl) _ c
  case meet ih ih' => exact .meet (ih (by assumption) hm _ c) (ih' (by assumption) hm _ c)
  case or ih ih' => exact .or (ih (by assumption) hm _ c) (ih' (by assumption) hm _ c)
  case exReg ih => exact .exReg (ih (by assumption) hm _ (extract_wk c _))
  case exLab ih => exact .exLab (ih (by assumption) hm _ (extract_wk c _))
  case bot => exact .bot
  all_goals cases c
  all_goals try first
    | exact toMode_reg (toDer orig) hm
    | exact toMode_lab (toDer orig) hm
    | exact at_reg hm orig (by assumption)
    | exact at_lab hm orig (by assumption)
  case fst.fst d ih _ c => exact .fst (ih d hm _ c)
  case snd.snd d ih _ c => exact .snd (ih d hm _ c)
  case lam.lam d ih _ c => exact .lam (ih d hm _ c)
  case pair.pair d e i j _ _ b c => exact .pair (i d hm _ b) (j e hm _ c)
  case fix.fix d e i j _ _ b c =>
    cases partial_mode hm
    exact .fix (i d hm _ b) (j e hm _ c)
  case sletReg.slet d e i j _ _ b c => exact .sletReg (i d hm _ b) (j e hm _ c)
  case sletLab.slet d e i j _ _ b c => exact .sletLab (i d hm _ b) (j e hm _ c)
  case app.app d v hv ih _ c => exact .app (ih d hm _ c) v hv
  case let_.let_ d ih _ c => exact .let_ (ih d hm _ c)
  case letpair.letpair d ih _ c => exact .letpair (ih d hm _ c)
  case case.case d e i j _ _ b c => exact .case (i d hm _ b) (j e hm _ c)
  case op.op d ih _ c => exact .op _ _ (ih d hm _ c)
  case opFresh.op hf d ih _ c => exact .opFresh _ _ hf (ih d hm _ c)
  case inhale.inhale d ih _ c =>
    cases partial_mode hm
    exact .inhale (ih d hm _ c)
  case exhale.exhale e hd d ih _ _ c => exact .exhale e hd (ih d hm _ c)
  case observe.observe e hd d ih _ c => exact .observe e hd (ih d hm _ c)
  case new.new d ih _ _ c => exact .new (ih d hm _ c)
  case par.par d e ht hu g _ _ ih _ c =>
    cases partial_mode hm
    exact .par (toDer d) (toDer e) ht hu (ih g hm _ c)
  case inhaleTotal.inhale ha d ih _ c =>
    cases μ with
    | tot => exact .inhaleTotal ha (ih d hm _ c)
    | part => exact .inhale (ih d hm _ c)
  case fixTotal.fix ρ hρ wf d e i j _ _ b c =>
    have x := i d hm _ b
    have y := j e hm _ (extract_wk c _)
    cases μ with
    | tot => exact .fixTotal ρ hρ wf x y
    | part => exact .fix x (.exLab (.narrowLab y (.prod (.refl _) (SubD.ex_wk_lower ρ hρ _))))
  -- In partial mode the two introductions can be separated. In total mode,
  -- the guard preserves the shared freshness or room premise.
  case newInhaleTotal.new ε ha d ih _ guard c =>
    cases c with
    | same => exact toMode_reg (toDer orig) hm
    | bind t b e =>
      cases μ with
      | tot => exact (guard rfl trivial).elim
      | part =>
        refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both ε) ?_
        refine at_reg (Mode.Below.refl _) ?_ e
        refine .inhale (rules := Regular) (𝓔 := HeapTypicality.effects N) (ε := (HeapTypicality.effects N).wk ε)
          ok (.conseq ok (.forgetReg ok d) ?_)
        rintro γ _ ⟨p, q, hp, ⟨hq, he⟩, hj⟩
        exact ⟨⟨p, q, hp, hq, hj⟩, he⟩
    | inhale _ c =>
      cases μ with
      | tot => exact .newInhaleTotal ha (ih d hm _ c)
      | part =>
        refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both ε) ?_
        refine .inhale (𝓔 := HeapTypicality.effects N) (ε := (HeapTypicality.effects N).wk ε) (.conseq (ih d hm _ c) ?_)
        rintro γ _ ⟨p, q, hp, ⟨hq, he⟩, hj⟩
        exact ⟨⟨p, q, hp, hq, hj⟩, he⟩
  case refillTotal.exhale ε a hd ha d ih _ guard c =>
    cases c with
    | same => exact toMode_reg (toDer orig) hm
    | bind t b e =>
      cases μ with
      | tot => exact (guard rfl trivial).elim
      | part =>
        refine .exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both ε) a hd ?_
        refine at_reg (Mode.Below.refl _) ?_ e
        refine .inhale (rules := Regular) (𝓔 := HeapTypicality.effects N) (ε := (HeapTypicality.effects N).wk ε)
          ok (.conseq ok (.forgetReg ok d) ?_)
        rintro γ _ ⟨p, q, hp, ⟨hq, he⟩, hj⟩
        exact ⟨⟨p, q, hp, hq, hj⟩, he⟩
    | inhale _ c =>
      cases μ with
      | tot => exact .refillTotal a hd ha (ih d hm _ c)
      | part =>
        refine .exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both ε) a hd ?_
        refine .inhale (𝓔 := HeapTypicality.effects N) (ε := (HeapTypicality.effects N).wk ε) (.conseq (ih d hm _ c) ?_)
        rintro γ _ ⟨p, q, hp, ⟨hq, he⟩, hj⟩
        exact ⟨⟨p, q, hp, hq, hj⟩, he⟩

theorem extract_reg {r s : RTm (model N) C u .reg} (c : Extract μ r s) (hm : Mode.Below μ m)
    (d : On G (HeapTypicality.effects N) Regular (.reg m L r P ε)) :
    Der G (HeapTypicality.effects N) (.reg μ L s P ε) :=
  targets d hm _ c

theorem extract_lab {r s : RTm (model N) C u (.lab v)} {M : LTyR (model N) C v}
    (c : Extract μ r s) (hm : Mode.Below μ m)
    (d : On G (HeapTypicality.effects N) Regular (.lab m L r M)) :
    Der G (HeapTypicality.effects N) (.lab μ L s M) :=
  targets d hm _ c

end SSA.BasePreservation.Expansion.Proofs
