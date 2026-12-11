module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured.Basic

@[expose] public section

/-! # Success for the registered control lane -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Lower.Structured

variable {T : Typing} {Γ Δ Ξ Ω : List String} {L : GC.LEnv}

theorem control {i : TypedInstr} (owns : Control.owns i.desc)
    (h : Runs T Γ Δ (Control.lowerOwned (lowerHooksOf (lower L)) i)
      (fun code => Hints.isEmpty i.hints ∨ code ≠ [])) : Runs T Γ Δ (lower L i) := by
  apply finish
  have eq : lowerDescWith (lanesWith L) (lower L) i =
      Control.lowerOwned (lowerHooksOf (lower L)) i := by
    obtain ⟨d, a, hints⟩ := i
    cases d <;> simp only [Instr.desc, Control.owns, Bool.false_eq_true] at owns
    all_goals first | contradiction | (
      simp only [lowerDescWith, Instr.desc, lanesWith, Control.lane, Control.owns,
        List.forIn_cons, ite_true, bind_pure, bind_assoc, bind_map_left, pure_bind]
      rfl)
  rw [eq]
  exact h

theorem blockTypeRuns {i : TypedInstr} {ft : FuncType} (ok : Results T i.info ft) :
    Runs T Γ Γ (blockTypeOf ft i) := by
  unfold blockTypeOf
  apply Runs.read
  cases ft with
  | mk ps rs =>
    cases rs with
    | cons => exact Runs.pure trivial
    | nil =>
      have h := ok.resolve_left (by simp)
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h]
      split
      · exact Runs.pure trivial
      · split <;> exact Runs.pure trivial

theorem labelRuns (l : Label) : Runs T Γ Γ (labelIdx l) := by
  unfold labelIdx
  apply Runs.get
  intro s _
  split
  · split <;> exact Runs.pure trivial
  · exact Runs.pure trivial

theorem labelsRun (ls : List Label) : Runs T Γ Γ (ls.mapM labelIdx) := by
  induction ls with
  | nil => exact Runs.pure trivial
  | cons l _ ih =>
    rw [List.mapM_cons]
    exact (labelRuns l).bind fun _ => ih.bind fun _ => Runs.pure trivial

theorem freshRuns (xs : List String) : Runs T Γ Γ (freshLoopLabel xs) := by
  unfold freshLoopLabel
  exact Runs.get fun _ _ => Runs.pure trivial

theorem iteRuns {a h l ft c} {b : Located (List TypedInstr)}
    {e : Option (Located (List TypedInstr))} (res : Results T a ft)
    (test : Runs T Γ Δ (lower L c)) (yes : Runs T Δ Ξ (b.desc.mapM (lower L)))
    (no : Runs T Δ Ω (((e.map (·.desc)).getD []).mapM (lower L))) :
    Runs T Γ Δ (lower L (.mk (.if_ l ft c b e) a h)) := by
  apply control rfl
  simp only [Control.lowerOwned, Instr.desc]
  apply Runs.read
  refine Runs.bind (blockTypeRuns res) fun _ => test.bind fun _ =>
    Runs.bind (Runs.inside yes.seq) fun _ => ?_
  cases e with
  | none => exact Runs.bind (Runs.pure trivial) fun _ => Runs.pure (.inr (by simp))
  | some => exact Runs.bind (Runs.inside no.seq) fun _ => Runs.pure (.inr (by simp))

private theorem singleton {i : TypedInstr} (h : Runs T Γ Δ ([i].mapM (lower L))) :
    Runs T Γ Δ (lower L i) := by
  intro s hs
  obtain ⟨cs, t, he, ht, hl, hr, _⟩ := h s hs
  simp only [List.mapM_cons, List.mapM_nil, ReaderT.run_bind, StateT.run_bind] at he
  cases hx : ((lower L i).run T).run s with
  | error => simp [hx, bind, Except.bind] at he
  | ok p =>
    obtain ⟨code, u⟩ := p
    rw [hx] at he
    change Except.ok (ε := String) ([code], u) = _ at he
    cases he
    exact ⟨_, _, rfl, ht, hl, hr, trivial⟩

theorem whileRuns {a h c} {l : Option Label} {s : Option TypedInstr}
    {b : Located (List TypedInstr)} (test : Runs T Γ Δ (lower L c))
    (body : Runs T Δ Ξ (b.desc.mapM (lower L)))
    (next : Runs T (if l.isSome then Δ else Ξ) Ω (s.toList.mapM (lower L))) :
    Runs T Γ Γ (lower L (.mk (.while_ l c s b) a h)) := by
  apply control rfl
  simp only [Control.lowerOwned, Instr.desc]
  apply Runs.read
  refine Runs.bind (freshRuns _) fun _ => ?_
  cases s <;> cases l
  case some.some =>
    apply Runs.inside
    refine test.bind fun _ => Runs.bind (Runs.inside (Δ := Ω) ?_) fun _ =>
      Runs.pure (.inr (by simp))
    exact Runs.bind (Runs.inside body.seq) fun _ =>
      (singleton next).bind fun _ => Runs.pure trivial
  case some.none =>
    apply Runs.inside
    exact test.bind fun _ => Runs.bind (Runs.inside (body.seq.bind fun _ =>
      next.bind fun _ => Runs.pure trivial)) fun _ => Runs.pure (.inr (by simp))
  all_goals
    apply Runs.inside
    exact test.bind fun _ => Runs.bind (Runs.inside (body.seq.bind fun _ =>
      Runs.bind (Runs.pure trivial) fun _ => Runs.pure trivial)) fun _ =>
        Runs.pure (.inr (by simp))

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured
