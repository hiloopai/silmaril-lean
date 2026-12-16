module

public import Silmaril.Dwarf.Info.Framing.Defs
import Silmaril.Dwarf.Info.Traversal.Thms

public section
namespace Silmaril.Proofs.Dwarf.Info.Framing

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Framing

variable {s : Session} {st mid last : State} {m : Mark} {xs ys : List Mark} {n g : Nat}

theorem start_sound {p : Profile} {e : Wire.Endian} {sec : Sections} {obj : Nat} {sp : Space}
    (ok : start p e sec obj sp = .ok s) :
    s.endian = e ∧ s.objectId = obj ∧ s.space = sp ∧ sec sp.sectionId = some s.data ∧
      ∃ abbr, sec .abbrev = some abbr ∧ Traversal.Run (.ofBytes abbr) s.tables := by
  unfold start at ok
  split at ok
  · split at ok
    · cases ok
      exact ⟨rfl, rfl, rfl, by assumption, _, by assumption, Traversal.scan_sound (by assumption)⟩
    · rename_i abbr data ha hd _ _ _
      cases h : Traversal.scanWith true p abbr <;> simp [h, Except.map] at ok
      subst s
      exact ⟨rfl, rfl, rfl, hd, _, ha, Traversal.scan_with h⟩
  · contradiction

theorem span (ok : s.step st = .ok (m, mid)) :
    m.extent.start = st.pos ∧ st.pos < mid.pos ∧ m.extent.stop = mid.pos ∧ mid.pos ≤ s.data.size := by
  unfold Session.step at ok
  split at ok
  · contradiction
  · split at ok
    · cases ok; assumption
    · contradiction

theorem append (a : Path s st xs mid) (b : Path s mid ys last) : Path s st (xs ++ ys) last := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem tiling (a : Path s st xs last) : Tables.Tiling st.pos last.pos (xs.map Mark.extent) := by
  induction a with
  | nil => exact .empty _
  | cons h _ ih =>
    obtain ⟨startEq, lt, endEq, _⟩ := span h
    rw [← startEq, ← endEq] at lt
    rw [← startEq]
    rw [← endEq] at ih
    exact .next lt ih

theorem length_bound (a : Path s st xs last) (hs : st.pos ≤ s.data.size) :
    st.pos + xs.length ≤ last.pos ∧ last.pos ≤ s.data.size := by
  induction a with
  | nil => simp [hs]
  | cons h _ ih =>
    obtain ⟨_, lt, _, lim⟩ := span h
    obtain ⟨lo, hi⟩ := ih lim
    simp only [List.length_cons]
    omega

private theorem acc (s : Session) (g n : Nat) (st : State) (pre : List Mark) :
    Session.chunk.go s g st pre n =
      (s.chunk st n g).map (fun (ms, last) => (pre.reverse ++ ms, last)) := by
  induction n generalizing st pre with
  | zero => simp [Session.chunk, Session.chunk.go, Except.map]
  | succ n ih =>
    unfold Session.chunk
    rw [Session.chunk.go, Session.chunk.go]
    split
    · simp [Except.map]
    · split
      · rfl
      · rename_i m next _
        rw [ih next (m :: pre), ih next [m]]
        cases s.chunk next n g <;> simp [Except.map]

theorem chunk_succ (s : Session) (st : State) (n g : Nat) :
    s.chunk st (n + 1) g =
      if s.finished st || g < st.pos then .ok ([], st)
      else match s.step st with
        | .error e => .error e
        | .ok (m, mid) => (s.chunk mid n g).map (fun (ms, last) => (m :: ms, last)) := by
  rw [Session.chunk, Session.chunk.go]
  split
  · rfl
  · split
    · rename_i eq; simp only [eq]
    · rename_i eq; simp only [eq]; rw [acc]; rfl

theorem chunk_path (ok : s.chunk st n g = .ok (xs, last)) :
    Path s st xs last ∧ xs.length ≤ n ∧ (xs.length = n ∨ s.finished last ∨ g < last.pos) := by
  induction n generalizing st xs with
  | zero => cases ok; exact ⟨.nil _, by simp⟩
  | succ n ih =>
    rw [chunk_succ] at ok
    split at ok
    · rename_i done
      cases ok
      exact ⟨.nil _, by simp, .inr (by simpa using done)⟩
    · split at ok
      · contradiction
      · rename_i m mid h
        cases eq : s.chunk mid n g <;> simp [eq, Except.map] at ok
        rename_i pair
        obtain ⟨ys, next⟩ := pair
        obtain ⟨rfl, rfl⟩ := ok
        obtain ⟨path, le, stop⟩ := ih eq
        exact ⟨.cons h path, by simpa, by simpa using stop⟩

theorem prefix_path (h : Reached s st) : ∃ xs, Path s initial xs st := by
  induction h with
  | zero => exact ⟨[], .nil _⟩
  | next _ ok ih =>
    obtain ⟨_, pre⟩ := ih
    exact ⟨_, append pre (chunk_path ok).1⟩

theorem scan_path (ok : s.scan = .ok (xs, last)) : Path s initial xs last ∧ s.finished last := by
  obtain ⟨path, _, stop⟩ := chunk_path ok
  have lim := length_bound path (Nat.zero_le _)
  exact ⟨path, by rcases stop with eq | done | gt <;> first | exact done | omega⟩

theorem chunk_add (s : Session) (st : State) (n k g : Nat) :
    s.chunk st (n + k) g = (s.chunk st n g).bind fun (xs, mid) =>
      (s.chunk mid k g).map fun (ys, last) => (xs ++ ys, last) := by
  induction n generalizing st with
  | zero =>
    rw [Nat.zero_add]
    change _ = (s.chunk st k g).map _
    cases s.chunk st k g <;> rfl
  | succ n ih =>
    rw [Nat.succ_add, chunk_succ, chunk_succ]
    split
    · rename_i done
      cases k with
      | zero => rfl
      | succ k => simp [Except.bind, chunk_succ, done, Except.map]
    · cases run : s.step st with
      | error => rfl
      | ok val =>
        obtain ⟨mark, cur⟩ := val
        simp only [ih]
        cases s.chunk cur n g with
        | error => rfl
        | ok val =>
          obtain ⟨marks, next⟩ := val
          simp only [Except.bind, Except.map]
          cases s.chunk next k g <;> rfl

private theorem unfinished (ok : s.step st = .ok (m, mid)) : s.finished st = false := by
  obtain ⟨_, lt, _, le⟩ := span ok
  simp [Session.finished, Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le)]

theorem whole (path : Path s st xs last) (done : s.finished last) (budget : xs.length ≤ n) :
    s.chunk st n s.data.size = .ok (xs, last) := by
  induction path generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ => simp [chunk_succ, done]
  | cons run _ ih =>
    cases n with
    | zero => simp at budget
    | succ n =>
      obtain ⟨_, lt, _, le⟩ := span run
      have enough := ih done (n := n) (by simpa using budget)
      rw [chunk_succ, ite_eq_right (by simp [unfinished run]; omega), run]
      simp [enough, Except.map]

/-- Every successful prefix is an initial segment of a finished path. -/
theorem extends_path {zs : List Mark} (pre : Path s st xs mid) (full : Path s st zs last)
    (done : s.finished last) : ∃ ys, zs = xs ++ ys ∧ Path s mid ys last := by
  induction pre generalizing zs with
  | nil => exact ⟨_, rfl, full⟩
  | cons h _ ih =>
    cases full with
    | nil => simp [unfinished h] at done
    | cons h' tail =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (h.symm.trans h'))
      obtain ⟨ys, eq, trail⟩ := ih tail
      exact ⟨ys, by simp [eq], trail⟩

end Silmaril.Proofs.Dwarf.Info.Framing
