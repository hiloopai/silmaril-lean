module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Segments

/-! Infinite paths correspond to single streams, even with infinitely many choices. -/

public section

namespace SSA.Closure.Paths.Proofs

variable {M : Schema} {I : Runtime M} {A Z : Type} (g : Machine I A Z) (a : A) (t : Tape I)

theorem along_path (h : Along (g.run a) t) : g.Path a t := by
  let S := {p : A × Tape I // Along (g.run p.1) p.2}
  have step (p : S) : ∃ q : S, ∃ w, g.Step p.val.1 w q.val.1 ∧
      p.val.2 = Stream'.appendStream' w (Stream'.cons none q.val.2) := by
    obtain ⟨b, w, u, hb, e, hu⟩ := split_step g _ p.property
    exact ⟨⟨(b, u), hu⟩, w, hb, e⟩
  choose f hf using step
  let s := Stream'.iterate f ⟨(a,t), h⟩
  exact ⟨fun n => (s.get n).val.1, fun n => (s.get n).val.2, rfl, rfl, fun n => hf (s.get n)⟩

/-- Concatenate chosen words, writing a mandatory jump after each word.
Even an empty word contributes one letter. -/
private def emit (ws : Nat → Word I) (i : Nat) : Word I → Nat → Action I
  | [], 0 => none
  | [], n+1 => emit ws (i+1) (ws (i+1)) n
  | a :: _, 0 => a
  | _ :: u, n+1 => emit ws i u n

private theorem emit_eq (ws : Nat → Word I) (i : Nat) (w : Word I) :
    emit ws i w = Stream'.appendStream' w (Stream'.cons none (emit ws (i+1) (ws (i+1)))) := by
  induction w with
  | nil => funext n; cases n <;> rfl
  | cons a w ih =>
    rw [Stream'.cons_append_stream, ← ih]
    funext n
    cases n <;> rfl

theorem stitch (ws : Nat → Word I) :
    ∃ s : Nat → Tape I, ∀ n, s n = Stream'.appendStream' (ws n) (Stream'.cons none (s (n+1))) :=
  ⟨fun i => emit ws i (ws i), fun n => emit_eq ws n _⟩

theorem forever_path : g.Forever a ↔ ∃ t, g.Path a t := by
  constructor
  · rintro ⟨x, h0, hs⟩
    choose w hw using hs
    exact ⟨_, x, fun i => emit w i (w i), h0, rfl, fun n => ⟨w n, hw n, emit_eq w n _⟩⟩
  · rintro ⟨_, x, _, h0, _, hs⟩
    exact ⟨x, h0, fun n => (hs n).imp fun _ h => h.1⟩

end SSA.Closure.Paths.Proofs
