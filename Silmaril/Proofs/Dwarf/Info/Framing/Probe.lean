module

public import Silmaril.Dwarf.Info.Framing.Defs
import Silmaril.Proofs.Dwarf.Info.Framing.Path
import Silmaril.Proofs.Dwarf.Info.Framing.Bridge

public section
namespace Silmaril.Proofs.Dwarf.Info.Framing

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Framing
variable {s : Session} {st last : State} {xs : List Mark} {n g : Nat} {ans : Option Mark}

private theorem before (path : Path s st xs last) (lt : g < st.pos) : atStart xs g = none := by
  induction path with
  | nil => rfl
  | cons run _ ih =>
    obtain ⟨eq, lo, _⟩ := span run
    simpa [atStart, eq, Nat.ne_of_gt lt] using ih (Nat.lt_trans lt lo)

private theorem past (path : Path s st xs last) (le : last.pos ≤ g) : atStart xs g = none := by
  induction path with
  | nil => rfl
  | cons run tail ih =>
    obtain ⟨eq, lo, _, lim⟩ := span run
    have h := (length_bound tail lim).1
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le lo (show _ ≤ g by omega))
    simpa [atStart, eq, ne] using ih le

theorem chunk_answer (ready : Reached s st) (ok : s.chunk st n g = .ok (xs, last))
    (lo : st.pos ≤ g) (hi : g < last.pos ∨ s.finished last) :
    Answered s g (atStart xs g) := by
  obtain ⟨ys, prefixPath⟩ := prefix_path ready
  refine ⟨_, last, append prefixPath (chunk_path ok).1, hi, ?_⟩
  have miss := past prefixPath lo
  unfold atStart at miss ⊢
  simp [List.find?_append, miss]

private theorem agree {other : State} {ys : List Mark}
    (a : Path s st xs last) (b : Path s st ys other)
    (ha : g < last.pos ∨ s.finished last) (hb : g < other.pos ∨ s.finished other) :
    atStart xs g = atStart ys g := by
  have empty {st last : State} {ms : List Mark} (h : g < st.pos ∨ s.finished st)
      (tail : Path s st ms last) : atStart ms g = none := by
    rcases h with lt | done
    · exact before tail lt
    · cases tail with
      | nil => rfl
      | cons run =>
        have := span run
        simp only [Session.finished, Bool.and_eq_true, beq_iff_eq] at done
        omega
  induction a generalizing ys with
  | nil => exact (empty ha b).symm
  | cons run tail ih =>
    cases b with
    | nil => exact empty hb (.cons run tail)
    | cons run' tail' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (run.symm.trans run'))
      have eq := ih tail' ha
      unfold atStart at eq ⊢
      simp only [List.find?_cons, eq]

theorem answer_unique {a b : Option Mark} (x : Answered s g a) (y : Answered s g b) : a = b := by
  obtain ⟨_, _, px, hx, rfl⟩ := x
  obtain ⟨_, _, py, hy, rfl⟩ := y
  exact agree px py hx hy

theorem answer_scan (answer : Answered s g ans) (ok : s.scan = .ok (xs, last)) :
    ans = atStart xs g :=
  answer_unique answer ⟨xs, last, (scan_path ok).1, .inr (scan_path ok).2, rfl⟩

theorem answer_strict {p : Profile} {e : Wire.Endian} {sec : Sections} {obj : Nat} {sp : Space}
    {idx : Traversal.Index} (origin : start p e sec obj sp = .ok s)
    (answer : Answered s g ans) (ok : Traversal.decode p e sec obj sp = .ok idx) :
    ans = (idx.atStart g).map project := by
  obtain ⟨_, eq, scan⟩ := strict_scan ok
  cases Except.ok.inj (origin.symm.trans eq)
  exact (answer_scan answer scan).trans (lookup_map idx g)

theorem advance_chunk {cp next : Checkpoint s} (ok : cp.advance n g = .ok (xs, next)) :
    s.chunk cp.state n g = .ok (xs, next.state) := by
  unfold Checkpoint.advance at ok
  split at ok
  · contradiction
  · cases ok; assumption

theorem probe_answer {cp next : Checkpoint s} (ok : cp.probe n g = .ok (.answer ans, next)) :
    Answered s g ans := by
  unfold Checkpoint.probe at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rename_i run
      split at ok
      · rename_i hi
        cases ok
        exact chunk_answer cp.checked (advance_chunk run) (by omega) (by simpa using hi)
      · cases ok

theorem probe_pending {cp next : Checkpoint s} (ok : cp.probe n g = .ok (.pending, next)) :
    cp.state.pos + n ≤ next.state.pos ∧ next.state.pos ≤ g ∧ s.finished next.state = false := by
  unfold Checkpoint.probe at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rename_i run
      split at ok
      · cases ok
      · rename_i hi
        cases ok
        have more : next.state.pos ≤ g ∧ s.finished next.state = false := by simpa using hi
        obtain ⟨ys, pre⟩ := prefix_path cp.checked
        obtain ⟨path, _, complete⟩ := chunk_path (advance_chunk run)
        have lim := (length_bound pre (Nat.zero_le _)).2
        have le := (length_bound path lim).1
        simp only [more.2, Bool.false_eq_true, false_or] at complete
        exact ⟨by omega, more⟩

theorem chunk_total (ready : Reached s st) (ok : s.scan = .ok (xs, last)) (count goal : Nat) :
    ∃ marks next, s.chunk st count goal = .ok (marks, next) := by
  obtain ⟨ys, pre⟩ := prefix_path ready
  obtain ⟨full, done⟩ := scan_path ok
  obtain ⟨zs, zsEq, path⟩ := extends_path pre full done
  clear ready pre zsEq
  induction count generalizing st zs with
  | zero => exact ⟨[], st, rfl⟩
  | succ n ih =>
    rw [chunk_succ]
    split
    · exact ⟨[], st, rfl⟩
    · cases path with
      | nil => simp_all
      | cons h tail =>
        rw [h]
        obtain ⟨ms, cur, eq⟩ := ih _ tail
        simp [eq, Except.map]

end Silmaril.Proofs.Dwarf.Info.Framing
