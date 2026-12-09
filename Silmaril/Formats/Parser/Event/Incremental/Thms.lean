module

public import Silmaril.Formats.Parser.Event.Incremental.Defs
import Silmaril.Proofs.Formats.Parser.Event.Incremental

/-! # Chunk invariance and observable error prefixes -/

public section

namespace Silmaril.Formats.Parser.Event.Machine

universe u v w x
variable {S : Type u} {I : Type v} {O : Type w} {Err : Type x} (m : Machine S I O Err)

@[simp] theorem feed_nil (s : Except Err S) : m.feed s [] = (s, []) := by
  cases s <;> simp [feed]

@[simp] theorem feed_error (e : Err) (xs : List I) : m.feed (.error e) xs = (.error e, []) := by
  simp [feed]

@[simp] theorem feed_singleton (s : S) (i : I) : m.feed (.ok s) [i] = m.step s i := by
  simp [feed, feed_nil]

theorem feed_append (s : Except Err S) (xs ys : List I) :
    m.feed s (xs ++ ys) =
      let a := m.feed s xs
      let b := m.feed a.1 ys
      (b.1, a.2 ++ b.2) :=
  Proofs.Formats.Parser.Event.feed_append m s xs ys

theorem feed_prefix (s : Except Err S) (xs ys : List I) :
    (m.feed s xs).2 <+: (m.feed s (xs ++ ys)).2 := by
  rw [feed_append]
  exact ⟨_, rfl⟩

theorem feed_append_error {s : Except Err S} {xs : List I} {e : Err} {out : List O}
    (h : m.feed s xs = (.error e, out)) (ys : List I) :
    m.feed s (xs ++ ys) = (.error e, out) := by
  simp [feed_append, h]

/-- An error during feed persists across suffixes and suppresses EOF. This
does not apply to an error detected only by finish. -/
theorem run_append_error {xs : List I} {e : Err} {out : List O}
    (h : m.feed (.ok m.init) xs = (.error e, out)) (ys : List I) :
    m.run (xs ++ ys) = (.error e, out) := by
  rw [run, feed_append_error m h ys, complete]

theorem feedChunks_eq (s : Except Err S) (chunks : List (List I)) :
    m.feedChunks s chunks = m.feed s chunks.flatten :=
  Proofs.Formats.Parser.Event.feedChunks_eq m s chunks

/-- Equality includes the terminal verdict and all committed output. -/
theorem runChunks_eq (chunks : List (List I)) :
    m.runChunks chunks = m.run chunks.flatten := by
  rw [runChunks, feedChunks_eq, run]

theorem parse?_eq_some_iff (xs : List I) (out : List O) :
    m.parse? xs = some out ↔ m.run xs = (.ok (), out) := by
  unfold parse?
  obtain ⟨status, os⟩ := m.run xs
  cases status <;> simp

end Silmaril.Formats.Parser.Event.Machine
