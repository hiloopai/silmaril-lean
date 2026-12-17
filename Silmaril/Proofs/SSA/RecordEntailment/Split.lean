module

public import Silmaril.SSA.RecordEntailment.Defs
public import Silmaril.SSA.BaseRecordEquality.Meet.Thms

/-! Split a label binding with all interface effects forgotten, keeping the actual exits. -/

public section

namespace SSA.RecordEntailment.Proofs
open Ref SSA.Std BasePreservation.Escape BaseStructure BaseRecordEquality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy} {Y : sig.Ty}
  {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {t : RTm (model N) Γ l (.lab j)} {f : RTm (model N) Γ j (.lab k)}

theorem hide_grade (V : LTyR (model N) (Y :: Γ) k) : (V.set .none).ex = V.ex.set .none := by
  induction V <;> simp_all [LTyR.ex, LTyR.set]

theorem inclusion (V : LTyR (model N) (Y :: Γ) k) : SubD V.ex.wk V := by
  induction V with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr => exact .arr (fun ⟨⟨_, y⟩, _⟩ _ h => ⟨y, h⟩) (Fx.le_refl _)

theorem sides (M U : LTyR (model N) Γ k) :
    SubD ((M.meet U).set .none) (M.set .none) ∧ SubD ((M.meet U).set .none) (U.set .none) := by
  induction M with
  | top => cases U; exact ⟨.top, .top⟩
  | arr =>
    cases U
    exact ⟨.arr (fun _ _ => Or.inl) (Fx.le_refl _), .arr (fun _ _ => Or.inr) (Fx.le_refl _)⟩
  | prod _ _ a b =>
    cases U with
    | prod u v => exact ⟨.prod (a u).1 (b v).1, .prod (a u).2 (b v).2⟩

theorem combine {K J : LTyR (model N) Γ j}
    (d : Proven (.lab .part (K.set .none) f (M.set .none)))
    (e : Proven (.lab .part (J.set .none) f (U.set .none))) :
    Proven (.lab .part ((K.meet J).set .none) f ((M.meet U).set .none)) := by
  rw [← set_none_meet M U]
  exact .meet (.narrowLab d (sides K J).1) (.narrowLab e (sides K J).2)

theorem hide {K : LTyR (model N) (Y :: Γ) j} {V : LTyR (model N) (Y :: Γ) k}
    (d : Proven (.lab .part (K.set .none) f.wk (V.set .none))) :
    Proven (.lab .part (K.ex.set .none) f (V.ex.set .none)) := by
  rw [← hide_grade, ← hide_grade]
  exact .exLab (.narrowLab d (inclusion _))

private theorem sub_grade (h : SubD M U) : SubD (M.set .none) (U.set .none) := by
  induction h with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr a _ => exact .arr a (Fx.le_refl _)

private def Split (L : LTyR (model N) Γ l) (t : RTm (model N) Γ l (.lab j))
    (f : RTm (model N) Γ j (.lab k)) (M : LTyR (model N) Γ k) : Prop :=
  ∃ K : LTyR (model N) Γ j, Proven (.lab .part L t (K.set .none)) ∧
    Proven (.lab .part (K.set .none) f (M.set .none))

private def Test : Site.J N → Prop
  | .lab _ L (.slet t f) M => Split L t f M
  | _ => True

private theorem inversion {i : Site.J N} (d : Proven i) : Test i := by
  induction d
  all_goals try exact trivial
  case sletLab a b _ _ =>
    have p := (toMode_lab b (Mode.Below.part _)).thenLab Fx.none
    rw [Standard.seq_none, Standard.seq_none] at p
    exact ⟨_, .subLab (toMode_lab a (Mode.Below.part _)) (SubD.set_none _), p⟩
  case subLab t _ h ih =>
    cases t <;> try exact trivial
    obtain ⟨K, a, b⟩ := ih
    exact ⟨K, a, .subLab b (sub_grade h)⟩
  case narrowLab _ t _ h ih =>
    cases t <;> try exact trivial
    obtain ⟨K, a, b⟩ := ih
    exact ⟨K, .narrowLab a h, b⟩
  case meet _ _ t _ _ ih ik =>
    cases t <;> try exact trivial
    obtain ⟨K, a, b⟩ := ih
    obtain ⟨J, c, e⟩ := ik
    exact ⟨K.meet J, set_none_meet K J ▸ a.meet c, combine b e⟩
  case exLab _ t _ ih =>
    cases t <;> try exact trivial
    obtain ⟨K, a, b⟩ := ih
    exact ⟨K.ex, hide_grade K ▸ Der.exLab a, hide b⟩
  case frameLab M t _ F ih =>
    cases t <;> try exact trivial
    obtain ⟨K, a, b⟩ := ih
    refine ⟨K.star F, ?_, ?_⟩
    · rw [LTyR.set_star]; exact a.frameLab F
    · rw [LTyR.set_star, LTyR.set_star]; exact b.frameLab F
  case thenLab M t _ φ ih =>
    cases t <;> try exact trivial
    obtain ⟨K, a, b⟩ := ih
    refine ⟨K, ?_, ?_⟩
    · have h := (a.thenLab φ).subLab (SubD.set_none _)
      rwa [LTyR.set_seq, LTyR.set_set] at h
    · rw [LTyR.set_seq]; exact b
  case forgetLab _ t _ ih =>
    cases t <;> try exact trivial
    exact ih
  case eqEffectLab _ _ t _ _ he _ _ ih _ _ =>
    cases t <;> try exact trivial
    obtain ⟨K, a, b⟩ := ih
    exact ⟨K, a, he ▸ b⟩

theorem split {m : Mode} (d : Proven (.lab m L (.slet t f) M)) :
    ∃ K : LTyR (model N) Γ j, Proven (.lab .part L t (K.set .none)) ∧
      Proven (.lab .part (K.set .none) f (M.set .none)) :=
  inversion d

end SSA.RecordEntailment.Proofs
