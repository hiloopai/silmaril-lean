module

public import Silmaril.SSA.BasePreservation.LoopNaturality.Defs
import Silmaril.Proofs.SSA.BasePreservation.Invariant.Probe

/-! Recover the entry contract at the first exit. For total fix use
the witness from the existential entry at this call. -/

public section

namespace SSA.BasePreservation.LoopNaturality.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l j k i : sig.LTy}
  {L : LTyR (model N) Γ l} {K M : LTyR (model N) Γ k} {m : Mode}

private theorem included (h : ∀ γ x, M.at γ x ⊆ K.at γ x) : SubD K (M.set .none) := by
  induction K with
  | top => cases M; exact .top
  | prod _ _ ih ik => cases M; exact .prod (ih (fun γ x => h γ (.inl x))) (ik (fun γ x => h γ (.inr x)))
  | arr => cases M; exact .arr (fun γ => h γ.1 γ.2) (Fx.le_none _)

private theorem first {R : LTyR (model N) Γ i} (d : Proven (.lab m (.prod K R) (.fst .stoup) M)) :
    ∀ γ x, M.at γ x ⊆ K.at γ x := by
  intro γ x w hw
  exact Invariant.Proofs.reached ((Invariant.Proofs.sound d γ x).triple) hw
    (.ret (.inl x : (model N).lab (.prod k i)) w) (Finset.disjoint_empty_left _)

private inductive Move : {k : sig.LTy} → RTm (model N) Γ l (.lab k) → RTm (model N) Γ l (.lab k) → Prop
  | exit {k : sig.LTy} (s : RTm (model N) Γ l (.lab k)) : Move (.fix s (.fst .stoup)) s
  | add {j k i : sig.LTy} (s : RTm (model N) Γ l (.lab j)) (t : RTm (model N) Γ (.prod j k) (.lab k))
      (u : RTm (model N) Γ (.prod j k) (.lab i)) : Move (.fix s t) (.fix s (.fst (.pair t u)))
  | drop {j k i : sig.LTy} (s : RTm (model N) Γ l (.lab j)) (t : RTm (model N) Γ (.prod j k) (.lab k))
      (u : RTm (model N) Γ (.prod j k) (.lab i)) : Move (.fix s (.fst (.pair t u))) (.fix s t)

private theorem weaken {A : sig.Ty} {t u : RTm (model N) Γ l (.lab k)} (c : Move t u) :
    Move (t.wk (A := A)) u.wk := by
  cases c
  · exact .exit _
  · exact .add _ _ _
  · exact .drop _ _ _

private def Moves : Site.J N → Prop
  | .lab m L s M => ∀ t, Move s t → Proven (.lab m L t (M.set .none))
  | _ => True

private theorem moves {z : Site.J N} (d : Proven z) : Moves z := by
  induction d
  all_goals try exact trivial
  all_goals intro s c
  case subLab h ih =>
    rw [← seq_none]
    exact .subLab (by rw [seq_none]; exact ih s c) (h.seq_mono .none)
  case narrowLab h ih => exact .narrowLab (ih s c) h
  case meet ih ik =>
    rw [← seq_none, LTyR.meet_seq, seq_none, seq_none]
    exact .meet (ih s c) (ik s c)
  case exLab ih =>
    rw [← seq_none, LTyR.ex_seq, seq_none]
    exact .exLab (ih _ (weaken c))
  case frameLab F ih =>
    rw [LTyR.set_star]
    exact .frameLab (ih s c) F
  case thenLab δ ih =>
    rw [LTyR.set_seq]
    have h := Der.thenLab (ih s c) δ
    exact .subLab h (included (by simp only [LTyR.at_seq, LTyR.at_set]; exact fun _ _ _ a => a))
  case forgetLab ih => exact .forgetLab (ih s c)
  case eqEffectLab he _ _ ih _ _ => rw [← he]; exact ih s c
  case fix a b _ _ =>
    cases c with
    | exit => exact .subLab a (included (first b))
    | add _ _ u => exact .subLab (.fix a (RootBeta.expand (.fst _ u) (by trivial) b).1) (SubD.set_none _)
    | drop => exact .subLab (.fix a (RootBeta.project (.fst _ _) (by trivial) b).1) (SubD.set_none _)
  case fixTotal ρ he wf a b _ _ =>
    cases c with
    | exit =>
      apply Der.subLab a
      apply included
      intro γ x w hw
      rw [LTyR.at_ex] at hw
      obtain ⟨v, hv⟩ := hw
      simpa only [LTyR.at_wk] using first b (γ, v) x hv
    | add _ _ u =>
      exact .subLab (.fixTotal ρ he wf a (RootBeta.expand (.fst _ u.wk) (by trivial) b).1) (SubD.set_none _)
    | drop =>
      exact .subLab (.fixTotal ρ he wf a (RootBeta.project (.fst _ _) (by trivial) b).1) (SubD.set_none _)
  all_goals cases c

theorem strip {s : RTm (model N) Γ l (.lab k)} (h : Proven (.lab m L (direct s) M)) :
    Proven (.lab m L s (M.set .none)) :=
  moves h _ (.exit s)

theorem add {s : RTm (model N) Γ l (.lab j)} {t : RTm (model N) Γ (.prod j k) (.lab k)}
    (u : RTm (model N) Γ (.prod j k) (.lab i)) (h : Proven (.lab m L (.fix s t) M)) :
    Proven (.lab m L (.fix s (.fst (.pair t u))) (M.set .none)) :=
  moves h _ (.add s t u)

theorem drop {s : RTm (model N) Γ l (.lab j)} {t : RTm (model N) Γ (.prod j k) (.lab k)}
    {u : RTm (model N) Γ (.prod j k) (.lab i)} (h : Proven (.lab m L (.fix s (.fst (.pair t u))) M)) :
    Proven (.lab m L (.fix s t) (M.set .none)) :=
  moves h _ (.drop s t u)

end SSA.BasePreservation.LoopNaturality.Proofs
