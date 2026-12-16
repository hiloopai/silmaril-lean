module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Unique

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

/-- Total map from any recursive record to the sole state of a back edge. -/
private abbrev collapse (I : Model N S W) (Γ : Ctx S) (j : S.LTy) :
    RTm I Γ (.arr .unit) (.lab j) := const (.app .stoup .unit) j

private theorem collapse_sub (u : RTm I Γ l (.lab (.arr .unit))) (j : S.LTy) :
    (collapse I Γ j).ssubst u = const (.app u .unit) j := by
  induction j with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ RTm.pair a b

variable (E : PureEffects e)
include E

private theorem collapse_total (M : LTyR I Γ j) :
    Der sg e (.lab .tot (free I Γ (.arr .unit)) (collapse I Γ j) (M.set .one)) := by
  induction M with
  | top => exact .top
  | prod _ _ a b => exact .pair a b
  | arr A P _ =>
    have d : Der sg e (.reg .tot (free I Γ (.arr .unit)).wk (.app .stoup .unit) P e.one) :=
      (Der.stoup.app .unit (Fx.one_le _)).conseq (fun _ _ _ => trivial)
    have d' := d.lam (L := free I Γ (.arr .unit))
    rw [E.one] at d'
    exact d'

/-- Naturality changes the unused external record of the unit back edge. -/
private theorem ignore_exit {s : RTm I Γ l (.lab k)} (hs : Pure s) :
    LabEq sg e (.fix s (.snd .stoup)) (.fix .stoup (.snd .stoup)) (free I Γ (.arr .unit)) := by
  let U := free I Γ (.arr .unit)
  let a : RTm I Γ (.prod l (.arr .unit)) (.lab k) := s.ssubst (.fst .stoup)
  let b : RTm I Γ (.prod l (.arr .unit)) (.lab (.arr .unit)) := .snd .stoup
  have hb : Pure (.snd (.pair a b)) := ⟨pure_sub hs trivial, trivial⟩
  have hU : One U := rfl
  have hs' : Pure (RTm.fix (s.ssubst .stoup) (.snd .stoup) : RTm I Γ l (.lab (.arr .unit))) :=
    ⟨pure_sub hs trivial, trivial⟩
  have q : LabEq sg e (.fix (s.ssubst .stoup) (.snd .stoup)) (.fix .stoup (.snd (.pair a b))) U :=
    ⟨_, ControlEq.fixNat (u := s) (s := .stoup) (t := .snd .stoup)
      (d1 := lab E hs' hU)
      (d2 := lab E (t := .fix .stoup (.snd (.pair a b))) ⟨trivial, hb⟩ hU)⟩
  rw [ssubst_id] at q
  have hb' : LabEq sg e (.snd (.pair a b)) b U :=
    ⟨_, .andBeta2 (d1 := lab E hb hU) (d2 := lab E (t := b) trivial hU)⟩
  exact lab_chain q ⟨_, (ControlEq.reflLab (d1 := .stoup)).congFix hb'.choose_spec⟩

variable {t : RTm I Γ (.prod k j) (.lab j)} {J : LTyR I Γ j}

/-- On inaccessible inputs every round returns to another inaccessible
input. Only the mediator needs a total typing in the pinned simulation. -/
theorem infinite_fix {s : RTm I Γ l (.lab k)} (hs : Pure s) (ht : Pure t) (ha : Absorb sg e t)
    (h : ∀ γ x w, w ∈ J.at γ x → ¬ FiniteAt t γ x) :
    LabEq sg e (.fix s t) (const spin j) J := by
  obtain ⟨M, hm, spec⟩ := record (k := j) (fun γ x _ => ¬ FiniteAt t γ x)
    (fun π _ _ _ => move_infinite π)
  obtain ⟨D, hd, empty⟩ := record (I := I) (Γ := Γ) (k := k) (fun _ _ _ => False) (fun _ _ _ _ => id)
  let K := free I Γ k
  let U := free I Γ (.arr .unit)
  let b : RTm I Γ (.prod k (.arr .unit)) (.lab (.arr .unit)) := .snd .stoup
  let z := RTm.app b .unit
  let c := collapse I Γ j
  have hc : Pure c := pure_const (r := (.app .stoup .unit : RTm I Γ (.arr .unit) .reg)) trivial j
  have hz : Pure z := trivial
  have next γ x w (hw : w ∈ M.at γ x) : ∃ y, Edge t γ y x ∧ w ∈ M.at γ y := by
    obtain ⟨y, he, hy⟩ := infinite_step ((spec γ x w).mp hw)
    exact ⟨y, he, (spec ..).mpr hy⟩
  have typed (L : LTyR I Γ k) (hL : One L) : Der sg e (.lab .part (.prod L M) t M) := by
    apply typed_lab (L := .prod L M) E ht ⟨hL, hm⟩ hm
    intro γ x w hw y hy
    obtain ⟨v, hv, ok⟩ := next γ x w hw
    obtain rfl := Tree.ret_inj (hy.symm.trans hv)
    exact ok
  have square : LabEq sg e (t.ssubst (.pair (.fst .stoup) (c.ssubst b))) (c.ssubst b) M := by
    rw [collapse_sub]
    have a : LabEq sg e (.fst .stoup) (const z k) D :=
      empty_const E trivial hd (fun γ x w hw => (empty γ x w).mp hw)
    have eq : LabEq sg e (.pair (.fst .stoup) (const z j)) (const z (.prod k j)) (.prod D M) :=
      ⟨_, a.choose_spec.congPair (lab_refl E (pure_const hz _) hm).choose_spec⟩
    refine lab_chain (sub_lab E ⟨trivial, pure_const hz _⟩ (pure_const hz _) ht hm eq (typed D hd))
      (ha z M hz hm ?_)
    intro γ x w hw
    obtain ⟨y, he, _⟩ := next γ x w hw
    exact .inr ⟨.inr y, he⟩
  have d : Der sg e (.lab .part ((LTyR.prod K M).set .one) t (M.set .one)) := by
    rw [LTyR.set, (one_set _ : One K).set, hm.set]
    exact typed K (one_set _)
  have hsb : Pure (.fix s b) := ⟨hs, trivial⟩
  have q : LabEq sg e (.fix s t) (c.ssubst (.fix s b)) M :=
    ⟨_, square.choose_spec.fixSim (K := K) (M := M) (M' := U) (s := s) (t := t) (t' := b) (h := c)
      (φ := .one) (φ' := .one) (φh := .one) (h1 := .inl trivial)
      (d2 := d) (d3 := Der.snd (m := .part) .stoup) (d4 := collapse_total E M)
      (d5 := lab E (t := .fix s t) ⟨hs, ht⟩ hm) (d6 := lab E (pure_sub hc hsb) hm)⟩
  have eq := lab_chain q (sub_lab E hsb (v := .fix .stoup (.snd .stoup)) ⟨trivial, trivial⟩ hc hm
    (ignore_exit E hs) (lab E hc hm))
  rw [collapse_sub] at eq
  exact eq.sub (fun γ x w hw => (spec ..).mpr (h γ x w hw))

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
