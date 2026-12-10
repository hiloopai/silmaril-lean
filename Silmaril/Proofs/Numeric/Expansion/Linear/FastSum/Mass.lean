module

public import Silmaril.Numeric.Expansion.Linear.FastSum.Defs
import Silmaril.Numeric.Expansion.Linear.Thms
import Silmaril.Proofs.Numeric.Expansion.Linear.FastSum.Pass
import Mathlib.Tactic.Linarith

/-! Shewchuk's Lemma 15, in a form bounding the mass of a prefix
strictly before a selected word. Keep track of the room left by a gap
or an isolated pair of touching one-bit words in each input.
-/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.FastSum

open Silmaril.Numeric.Expansion Silmaril.Numeric.Expansion.Linear
open Silmaril.Numeric.Expansion.Linear.FastSum

variable {α : Type} {o : Ops α} {b : Bands α} {xs ys zs : List α} {w k : ℤ}

private theorem half (i : ℤ) : (2 : ℚ) ^ (i - 1) * 2 = 2 ^ i := by
  rw [← zpow_add_one₀ (by decide : (2 : ℚ) ≠ 0), sub_add_cancel]

/-- Before a word the mass fits in half its low quantum, except when
it is the second of a touching pair. Then three quarters suffice. -/
private def Room (b : Bands α) (m : ℚ) : List α → Prop
  | [] => True
  | x :: xs => m ≤ 2 ^ (b.low x - 1) ∨
      (b.high x = b.low x + 1 ∧ (∀ y, xs.head? = some y → b.high x < b.low y) ∧
       m + 2 ^ (b.low x - 2) ≤ 2 ^ b.low x)

private theorem room_zero (b : Bands α) (xs : List α) : Room b 0 xs := by
  cases xs with
  | nil => trivial
  | cons => exact Or.inl (by positivity)

private theorem room_step (hb : Fits o b) (hw : 2 ≤ w) {x : α} {m : ℚ}
    (hn : Shape o b .strong (x :: xs)) (hr : Room b m (x :: xs))
    (hx : b.high x ≤ b.low x + w) :
    m + |o.val x| + 2 ^ (b.high x - w - 1) ≤ 2 ^ b.high x ∧ Room b (m + |o.val x|) xs := by
  have hp := (hb x hn.1).2.2
  have hc : m + |o.val x| + 2 ^ (b.high x - w - 1) ≤ 2 ^ b.high x := by
    rcases hr with h | ⟨h, _, hm⟩
    · have ht := two_mono (show b.high x - w - 1 ≤ b.low x - 1 by omega)
      linarith only [ht, h, hp, half (b.low x)]
    · have ht := two_mono (show b.high x - w - 1 ≤ b.low x - 2 by omega)
      linarith only [ht, hm, hp]
  refine ⟨hc, ?_⟩
  cases xs with
  | nil => trivial
  | cons y ys =>
    rcases hn.2.2.1 y (by simp) with h | ⟨he, h | ⟨_, h1, h2⟩⟩
    · left
      have ht := two_mono (show b.high x ≤ b.low y - 1 by omega)
      have hz := zpow_pos (by decide : (0 : ℚ) < 2) (b.high x - w - 1)
      linarith only [hc, ht, hz]
    · contradiction
    · right
      rcases hr with hr | ⟨_, hgap, _⟩
      · refine ⟨h2, ?_, ?_⟩
        · intro z hz
          cases ys with
          | nil => contradiction
          | cons z' zs =>
            cases hz
            have hi := hn.2.2.2.1 rfl
            simp [isolated, he] at hi
            exact (hn.2.2.2.2.2.2.1 z (by simp)).resolve_right (fun ht => hi ht.1)
        · rw [show b.low y - 2 = b.low x - 1 by omega, ← he]
          linarith only [hp, hr, half (b.low x)]
      · exact ((hgap y rfl).ne he).elim

private theorem lift_ceiling (hw : 2 ≤ w) {i : ℤ} (hi : i ≤ k) {m : ℚ}
    (h : m + 2 ^ (i - w - 1) ≤ 2 ^ i) : m + 2 ^ (k - w - 1) ≤ 2 ^ k := by
  rcases hi.eq_or_lt with rfl | ht
  · exact h
  · have ha := two_mono (show i ≤ k - 1 by omega)
    have hc := two_mono (show k - w - 1 ≤ k - 1 by omega)
    have hz := zpow_pos (by decide : (0 : ℚ) < 2) (i - w - 1)
    linarith only [h, ha, hc, hz, half k]

private theorem lane (hb : Fits o b) (hw : 2 ≤ w)
    (hn : Shape o b .strong (xs ++ ys)) (hx : Width b w (xs ++ ys))
    (hk : ∀ x ∈ xs, b.high x ≤ k) :
    mass o xs + 2 ^ (k - w - 1) ≤ 2 ^ k ∧ Room b (mass o xs) ys := by
  suffices go : ∀ m : ℚ, m + 2 ^ (k - w - 1) ≤ 2 ^ k → Room b m (xs ++ ys) →
      m + mass o xs + 2 ^ (k - w - 1) ≤ 2 ^ k ∧ Room b (m + mass o xs) ys by
    have hc := two_mono (show k - w - 1 ≤ k by omega)
    simpa using go 0 (by simpa using hc) (room_zero ..)
  induction xs with
  | nil => intro m hc hr; simpa [mass] using And.intro hc hr
  | cons x xs ih =>
    intro m _ hr
    obtain ⟨hwidth, ht⟩ := List.forall_mem_cons.mp hx
    obtain ⟨htop, hrest⟩ := List.forall_mem_cons.mp hk
    obtain ⟨hc, hr⟩ := room_step hb hw hn hr hwidth
    rw [mass, ← add_assoc m]
    exact ih hn.2.2.2.2 ht hrest _ (lift_ceiling hw htop hc) hr

/-- Prefixes taken from the input containing the next word and from
the other input. All words already read are at most as large as x. -/
theorem prefix_mass (hb : Fits o b) (tight : TightHigh o b) (hw : 2 ≤ w)
    {x : α} {us vs : List α}
    (hx : Shape o b .strong (xs ++ x :: us)) (hy : Shape o b .strong (ys ++ vs))
    (wx : Width b w (xs ++ x :: us)) (wy : Width b w (ys ++ vs))
    (seen : ∀ z ∈ xs ++ ys, |o.val z| ≤ |o.val x|) :
    mass o xs + mass o ys ≤ 2 ^ (b.low x + w) := by
  have xn := (shape_normal hx).1 x (by simp)
  have xw := wx x (by simp)
  have bound (z : α) (hz : z ∈ xs ++ ys) : b.high z ≤ b.high x := by
    have zn : o.val z ≠ 0 := by
      rcases List.mem_append.mp hz with h | h
      · exact (shape_normal hx).1 _ (List.mem_append_left _ h)
      · exact (shape_normal hy).1 _ (List.mem_append_left _ h)
    by_contra! hc
    have ht := two_mono (show b.high x ≤ b.high z - 1 by omega)
    have hp := zpow_pos (by decide : (0 : ℚ) < 2) (b.low x)
    linarith only [ht, hp, (hb x xn).2.2, tight z zn, seen z hz]
  have room := (lane hb hw hx wx (fun z hz => bound z (List.mem_append_left _ hz))).2
  have cap := (lane hb hw hy wy (fun z hz => bound z (List.mem_append_right _ hz))).1
  rcases room with hr | ⟨he, _, hr⟩
  · have hc := lift_ceiling hw xw cap
    rw [add_sub_cancel_right] at hc
    linarith only [hr, hc]
  · have ha := two_mono (show b.high x + 1 ≤ b.low x + w by omega)
    have ht := two_mono (show b.low x ≤ b.high x by omega)
    have hp := zpow_pos (by decide : (0 : ℚ) < 2) (b.low x - 2)
    have hq := zpow_pos (by decide : (0 : ℚ) < 2) (b.high x - w - 1)
    rw [zpow_add_one₀ (by decide : (2 : ℚ) ≠ 0)] at ha
    linarith only [ha, ht, hp, hq, cap, hr]

/-- A cut in the merge consumes a prefix of each list. The next word
belongs to the first list in this orientation. -/
private def Cut (xs ys pre : List α) (x : α) : Prop :=
  ∃ l u r v, xs = l ++ x :: u ∧ ys = r ++ v ∧ pre.Perm (l ++ r)

private theorem cut_left {a x : α} (h : Cut xs ys zs x) : Cut (a :: xs) ys (a :: zs) x := by
  obtain ⟨l, u, r, v, rfl, rfl, hp⟩ := h
  exact ⟨a :: l, u, r, v, rfl, rfl, hp.cons _⟩

private theorem cut_right {a x : α} (h : Cut xs ys zs x) : Cut xs (a :: ys) (a :: zs) x := by
  obtain ⟨l, u, r, v, rfl, rfl, hp⟩ := h
  exact ⟨l, u, a :: r, v, rfl, rfl, (hp.cons _).trans List.perm_middle.symm⟩

private theorem merge_cut (le : α → α → Bool) {x : α} {ts : List α}
    (h : xs.merge ys le = zs ++ x :: ts) : Cut xs ys zs x ∨ Cut ys xs zs x := by
  induction xs generalizing ys zs with
  | nil =>
    right
    exact ⟨zs, ts, [], [], by simpa using h, rfl, by simp⟩
  | cons a xs ih =>
    induction ys generalizing zs with
    | nil =>
      left
      exact ⟨zs, ts, [], [], by simpa using h, rfl, by simp⟩
    | cons b ys ih' =>
      rw [List.cons_merge_cons] at h
      split at h
      · cases zs with
        | nil =>
          cases (List.cons.inj h).1
          exact Or.inl ⟨[], xs, [], b :: ys, rfl, rfl, by simp⟩
        | cons c zs =>
          obtain ⟨rfl, he⟩ := List.cons.inj h
          exact (ih he).imp cut_left cut_right
      · cases zs with
        | nil =>
          cases (List.cons.inj h).1
          exact Or.inr ⟨[], ys, [], a :: xs, rfl, rfl, by simp⟩
        | cons c zs =>
          obtain ⟨rfl, he⟩ := List.cons.inj h
          exact (ih' he).imp cut_right cut_left

private theorem perm_mass (o : Ops α) (h : xs.Perm ys) : mass o xs = mass o ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [mass, ih]
  | swap => simp [mass, add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem append_mass (o : Ops α) (xs ys : List α) :
    mass o (xs ++ ys) = mass o xs + mass o ys := by
  induction xs with
  | nil => simp [mass]
  | cons _ _ ih => simp [mass, ih, add_assoc]

private theorem budget_of_cuts {m : ℚ}
    (bound : ∀ pre x rest, zs = pre ++ x :: rest → m + mass o pre ≤ 2 ^ (b.low x + w)) :
    Budget o b w m zs := by
  induction zs generalizing m with
  | nil => trivial
  | cons x zs ih =>
    refine ⟨by simpa [mass] using bound [] x zs rfl, ih ?_⟩
    intro pre y rest he
    simpa [mass, add_assoc] using bound (x :: pre) y rest (by simp [he])

theorem merge_budget (hb : Fits o b) (tight : TightHigh o b) (hw : 2 ≤ w)
    (hx : Shape o b .strong xs) (hy : Shape o b .strong ys)
    (wx : Width b w xs) (wy : Width b w ys) : Budget o b w 0 (merge o xs ys) := by
  apply budget_of_cuts
  intro pre x rest he
  rw [zero_add]
  have sorted := merge_sorted hb (shape_normal hx) (shape_normal hy)
  rw [he] at sorted
  have seen : ∀ z ∈ pre, |o.val z| ≤ |o.val x| :=
    fun z hz => (List.pairwise_append.mp sorted).2.2 z hz x (by simp)
  have side (as bs : List α) (ha : Shape o b .strong as) (hb' : Shape o b .strong bs)
      (wa : Width b w as) (wb : Width b w bs) (hc : Cut as bs pre x) :
      mass o pre ≤ 2 ^ (b.low x + w) := by
    obtain ⟨l, u, r, v, rfl, rfl, hp⟩ := hc
    rw [perm_mass o hp, append_mass]
    exact prefix_mass hb tight hw ha hb' wa wb (fun z hz => seen z (hp.mem_iff.mpr hz))
  exact (merge_cut _ he).elim (side xs ys hx hy wx wy) (side ys xs hy hx wy wx)

end Silmaril.Proofs.Numeric.Expansion.Linear.FastSum
