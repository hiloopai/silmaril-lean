module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Effects.Defs

/-! # Lifting and projecting stateful executions with a history -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
open LambdaSSA.Semantics

universe u v w z
variable {Φ : Type u} {α : Type v} {σ : Type w} {ε : Type z} {p : Profile} {b e n l : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop}
  {emit : Φ → Value α → σ → Value α → σ → List ε}
  {env : Env α} {s t : σ} {a : LambdaSSA.Tm Φ} {v : Value α}
  {r : Flat p Φ l n} {i : Fin l} {S T : σ × List ε}
  {g : FiniteCFG p Φ b e n} {x y : Point α (σ × List ε)}

private theorem term_project (h : Tm.Eval (record instr emit) env a S v T) :
    Tm.Eval instr env a S.1 v T.1 ∧ S.2 <+: T.2 := by
  induction h with
  | var => exact ⟨.var, List.prefix_rfl⟩
  | unit => exact ⟨.unit, List.prefix_rfl⟩
  | op _ call ih =>
    exact ⟨.op ih.1 call.1, ih.2.trans ⟨_, call.2.symm⟩⟩
  | inl _ ih => exact ⟨.inl ih.1, ih.2⟩
  | inr _ ih => exact ⟨.inr ih.1, ih.2⟩
  | pair _ _ h k => exact ⟨.pair h.1 k.1, h.2.trans k.2⟩
  | let₁ _ _ h k => exact ⟨.let₁ h.1 k.1, h.2.trans k.2⟩
  | let₂ _ _ h k => exact ⟨.let₂ h.1 k.1, h.2.trans k.2⟩
  | case_inl _ _ h k => exact ⟨.case_inl h.1 k.1, h.2.trans k.2⟩
  | case_inr _ _ h k => exact ⟨.case_inr h.1 k.1, h.2.trans k.2⟩

private theorem term_lift (h : Tm.Eval instr env a s v t) (log : List ε) :
    ∃ log', Tm.Eval (record instr emit) env a (s, log) v (t, log') := by
  induction h generalizing log with
  | var => exact ⟨log, .var⟩
  | unit => exact ⟨log, .unit⟩
  | @op _ f _ _ s₁ s₂ va value _ call ih =>
    obtain ⟨mid, arg⟩ := ih log
    exact ⟨mid ++ emit f va s₁ value s₂, .op arg ⟨call, rfl⟩⟩
  | inl _ ih => obtain ⟨_, h⟩ := ih log; exact ⟨_, .inl h⟩
  | inr _ ih => obtain ⟨_, h⟩ := ih log; exact ⟨_, .inr h⟩
  | pair _ _ h k | let₁ _ _ h k | let₂ _ _ h k | case_inl _ _ h k | case_inr _ _ h k =>
    obtain ⟨mid, first⟩ := h log
    obtain ⟨last, second⟩ := k mid
    refine ⟨last, ?_⟩
    first
    | exact .pair first second
    | exact .let₁ first second
    | exact .let₂ first second
    | exact .case_inl first second
    | exact .case_inr first second

private theorem step_project (h : Flat.Step (record instr emit) env r S i v T) :
    Flat.Step instr env r S.1 i v T.1 ∧ S.2 <+: T.2 := by
  induction h with
  | br h =>
    obtain ⟨ha, pref⟩ := term_project h
    exact ⟨.br ha, pref⟩
  | let₁ h _ ih =>
    obtain ⟨ha, pref⟩ := term_project h
    exact ⟨.let₁ ha ih.1, pref.trans ih.2⟩
  | split h _ ih =>
    obtain ⟨ha, pref⟩ := term_project h
    exact ⟨.split ha ih.1, pref.trans ih.2⟩
  | switch j h _ ih =>
    obtain ⟨ha, pref⟩ := term_project h
    exact ⟨.switch j ha ih.1, pref.trans ih.2⟩

private theorem step_lift (h : Flat.Step instr env r s i v t) (log : List ε) :
    ∃ log', Flat.Step (record instr emit) env r (s, log) i v (t, log') := by
  induction h generalizing log with
  | br h =>
    obtain ⟨_, ha⟩ := term_lift (emit := emit) h log
    exact ⟨_, .br ha⟩
  | let₁ h _ ih | split h _ ih | switch _ h _ ih =>
    obtain ⟨mid, ha⟩ := term_lift (emit := emit) h log
    obtain ⟨_, hr⟩ := ih mid
    first | exact ⟨_, .let₁ ha hr⟩ | exact ⟨_, .split ha hr⟩ | exact ⟨_, .switch _ ha hr⟩

theorem transfer_project (step : Transfer (record instr emit) env g (s, []) x y) :
    Transfer instr env g s x.forget y.forget ∧ x.history <+: y.history := by
  obtain ⟨j, a, t, rfl⟩ := transfer_block step
  cases x with
  | entry =>
    obtain ⟨hj, h⟩ := step
    obtain ⟨jump, pref⟩ := step_project h
    exact ⟨⟨hj, jump⟩, pref⟩
  | block =>
    obtain ⟨hi, hj, h⟩ := step
    obtain ⟨jump, pref⟩ := step_project h
    exact ⟨⟨hi, hj, jump⟩, pref⟩

private theorem transfer_lift {dst : Point α σ} (step : Transfer instr env g s x.forget dst) :
    ∃ y, y.forget = dst ∧ Transfer (record instr emit) env g (s, []) x y := by
  obtain ⟨j, a, t, rfl⟩ := transfer_block step
  cases x with
  | entry =>
    obtain ⟨hj, h⟩ := step
    obtain ⟨log, jump⟩ := step_lift (emit := emit) h []
    exact ⟨.block j.val a (t, log), rfl, hj, jump⟩
  | block i v S =>
    obtain ⟨hi, hj, h⟩ := step
    obtain ⟨log, jump⟩ := step_lift (emit := emit) h S.2
    exact ⟨.block j.val a (t, log), rfl, hi, hj, jump⟩

theorem path_record_iff (emit : Φ → Value α → σ → Value α → σ → List ε) (path : Nat → Point α σ) :
    IsPath (Transfer instr env g s) path ↔
      ∃ trace, IsPath (Transfer (record instr emit) env g (s, [])) trace ∧
        Point.forget ∘ trace = path := by
  constructor
  · intro hp
    let A := fun k => {x : Point α (σ × List ε) // x.forget = path k}
    have advance : ∀ k (x : A k), ∃ y : A (k + 1),
        Transfer (record instr emit) env g (s, []) x.val y.val := by
      intro k x
      obtain ⟨y, hy, step⟩ := transfer_lift (emit := emit) (x := x.val) (x.property.symm ▸ hp.2 k)
      exact ⟨⟨y, hy⟩, step⟩
    let run : (k : Nat) → A k :=
      Nat.rec ⟨.entry, hp.1.symm⟩ (fun k x => (advance k x).choose)
    exact ⟨fun k => (run k).val, ⟨rfl, fun k => (advance k (run k)).choose_spec⟩,
      funext (fun k => (run k).property)⟩
  · rintro ⟨trace, hp, rfl⟩
    exact ⟨congrArg Point.forget hp.1, fun k => (transfer_project (hp.2 k)).1⟩

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite
