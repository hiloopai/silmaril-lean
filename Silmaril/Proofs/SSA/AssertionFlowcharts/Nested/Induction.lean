module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Fix

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

open PureLoop.Proofs (chain rev)

variable (E : PureEffects e)
include E

/-- Induct on the number of control formers, allowing the added
value variable used to compare arrows inside a recursive record. -/
private theorem bounded (n : Nat) {t : RTm I Γ l p} (h : Pure t) (hn : depth t < n) :
    Absorb sg e t := by
  induction n generalizing Γ l p with
  | zero => omega
  | succ n ih =>
    cases t with
    | stoup =>
      intro _ z M hz hm _
      exact lab_refl E (pure_const hz _) hm
    | top =>
      intro _ z M _ hm _
      exact lab_refl E (t := .top) trivial hm
    | @fst _ _ a b t =>
      intro _ z M hz hm hc
      obtain ⟨D, hd, no⟩ := record (I := I) (k := b) (fun _ _ _ => False) (fun _ _ _ _ => id)
      have q := ih (t := t) h (Nat.lt_of_succ_lt_succ hn) z (.prod M D) hz ⟨hm, hd⟩ (by
        rintro γ (x | y) w hw
        · exact hc γ x w hw
        · exact ((no ..).mp hw).elim)
      exact lab_chain ⟨_, q.choose_spec.congFst⟩ (fst_const E hz hm)
    | @snd _ _ a b t =>
      intro _ z M hz hm hc
      obtain ⟨D, hd, no⟩ := record (I := I) (k := a) (fun _ _ _ => False) (fun _ _ _ _ => id)
      have q := ih (t := t) h (Nat.lt_of_succ_lt_succ hn) z (.prod D M) hz ⟨hd, hm⟩ (by
        rintro γ (x | y) w hw
        · exact ((no ..).mp hw).elim
        · exact hc γ y w hw)
      exact lab_chain ⟨_, q.choose_spec.congSnd⟩ (snd_const E hz hm)
    | pair t u =>
      intro _ z M hz hm hc
      cases M with
      | prod A B =>
        have a := ih h.1 (by simp only [depth] at hn; omega) z A hz hm.1 (fun γ x => hc γ (.inl x))
        have b := ih h.2 (by simp only [depth] at hn; omega) z B hz hm.2 (fun γ x => hc γ (.inr x))
        exact ⟨_, a.choose_spec.congPair b.choose_spec⟩
    | lam t =>
      intro _ z M hz _ hc
      cases M with
      | arr A P φ =>
        have q := ih (t := t) h (Nat.lt_of_succ_lt_succ hn) z.wk P (pure_wk hz)
          (fun δ w hw => (hc δ.1 δ.2 w hw).wk)
        unfold RegEq at q
        rw [← const_wk hz, ← free_wk] at q
        exact ⟨_, q.choose_spec.congLam⟩
    | fix s t =>
      simp only [depth] at hn
      exact absorb_fix E h.2 (ih h.1 (by omega)) (ih h.2 (by omega))
        (fun _ => ih (pure_wk h.2) (by rw [RTm.wk, depth_ren]; omega))
    | app t v =>
      intro _ z P hz hc
      obtain ⟨M, hm, ok⟩ := can_record z t
      have q := ih (t := t) h (Nat.lt_of_succ_lt_succ hn) z M hz hm (fun γ x w hw => (ok γ x w).mp hw)
      exact project_const E hz hm q .here v (fun γ w hw => (ok ..).mpr (hc γ w hw))
    | let_ v t =>
      intro _ z P hz hc
      have q := ih (t := t) h (Nat.lt_of_succ_lt_succ hn) z.wk (P.wk.and (.eqTop v)) (pure_wk hz) (by
        rintro ⟨γ, x⟩ w ⟨hw, he⟩
        change x = I.val v γ at he
        subst x
        exact (hc γ w hw).wk)
      unfold RegEq at q
      rw [← const_wk hz, ← free_wk] at q
      exact chain ⟨_, q.choose_spec.congLet (h1 := fun _ => rfl)⟩ (let_const E hz v)
    | letpair v t =>
      intro _ z P hz hc
      have q := ih (t := t) h (Nat.lt_of_succ_lt_succ hn) z.wk.wk (P.wk.wk.and (.pairTop v))
        (pure_wk (pure_wk hz)) (by
          rintro ⟨⟨γ, x⟩, y⟩ w ⟨hw, he⟩
          have hh := hc γ w hw
          change I.val v γ = (x, y) at he
          simp only [RTm.den, he] at hh
          exact hh.wk.wk)
      unfold RegEq at q
      rw [← const_wk (pure_wk hz), ← const_wk hz, ← free_wk, ← free_wk] at q
      exact chain ⟨_, q.choose_spec.congLetpair (h1 := fun _ => rfl)⟩ (pair_const E hz v)
    | case v t u =>
      intro _ z P hz hc
      simp only [RTm.ssubst, const_wk hz]
      apply case_const E hz
      · apply ih h.1 (by simp only [depth] at hn; omega) _ _ (pure_wk hz)
        rintro ⟨γ, x⟩ w ⟨hw, he⟩
        have hh := hc γ w hw
        change I.val v γ = Sum.inl x at he
        simp only [RTm.den, he] at hh
        exact hh.wk
      · apply ih h.2 (by simp only [depth] at hn; omega) _ _ (pure_wk hz)
        rintro ⟨γ, x⟩ w ⟨hw, he⟩
        have hh := hc γ w hw
        change I.val v γ = Sum.inr x at he
        simp only [RTm.den, he] at hh
        exact hh.wk
    | abort v =>
      intro _ z P _ _
      exact ⟨_, ControlEq.botEq.conseqEq (h2 := fun γ => (I.val v γ).elim)⟩
    | slet _ _ =>
      simp only [depth] at hn
      exact absorb_slet E h.2 (ih h.1 (by omega)) (ih h.2 (by omega))
    | op | inhale | exhale | observe | new | par => exact False.elim h

theorem absorb {t : RTm I Γ l p} (h : Pure t) : Absorb sg e t :=
  bounded E (depth t + 1) h (Nat.lt_succ_self _)

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
