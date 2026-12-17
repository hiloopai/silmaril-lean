module

public import Silmaril.SSA.PoolScripts.Defs
import Mathlib.Tactic.Choose

/-! Enumerate all moves of one run, including those before each next mark. -/

public section
namespace SSA.PoolScripts.Proofs

variable {V : Type*} {T : Sys V} {x y : V}

/-- One move, with a finite (possibly empty) stretch of pool steps before it. -/
abbrev Leg (T : Sys V) (x : V) (b : Bool) (y : V) : Prop :=
  ∃ z, T.SReach x z ∧ T.move z b y

theorem finite_sequence (h : T.Reach x y) :
    ∃ (n : ℕ) (a : ℕ → V) (b : ℕ → Bool), a 0 = x ∧
      (∀ i < n, Leg T (a i) (b i) (a (i+1))) ∧ T.SReach (a n) y := by
  induction h with
  | refl => exact ⟨0, fun _ => x, fun _ => false, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim, .refl⟩
  | @tail u v h ht ih =>
    obtain ⟨n, a, b, h₀, hl, hs⟩ := ih
    rcases ht with st | ⟨c, hm⟩
    · exact ⟨n, a, b, h₀, hl, hs.tail st⟩
    · let a' := fun i => if i ≤ n then a i else v
      let b' := fun i => if i < n then b i else c
      refine ⟨n+1, a', b', by simp [a', h₀], ?_, by simp [a', Sys.SReach]; exact .refl⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · simpa only [a', b', ite_eq_left lt, ite_eq_left (Nat.le_of_lt lt),
          ite_eq_left (Nat.succ_le_of_lt lt)] using hl i lt
      · simp only [a', b', le_refl, lt_self_iff_false, Nat.not_succ_le_self, ↓reduceIte]
        exact ⟨u, hs, hm⟩

private inductive ToMark (T : Sys V) (I : V → Prop) : ℕ → V → Prop
  | now {x y : V} : Leg T x true y → I y → ToMark T I 0 x
  | later {x y : V} {b : Bool} {n : ℕ} : Leg T x b y → ToMark T I n y → ToMark T I (n+1) x

private theorem mark_reach {I : V → Prop} {z : V} (h : T.Reach x y)
    (hm : T.move y true z) (hi : I z) : ∃ n, ToMark T I n x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .now ⟨_, .refl, hm⟩ hi⟩
  | head ht _ ih =>
    obtain ⟨n, hn⟩ := ih
    rcases ht with hs | ⟨_, hv⟩
    · cases hn with
      | now leg hi =>
        obtain ⟨_, st, mv⟩ := leg
        exact ⟨_, .now ⟨_, st.head hs, mv⟩ hi⟩
      | later leg hnext =>
        obtain ⟨_, st, mv⟩ := leg
        exact ⟨_, .later ⟨_, st.head hs, mv⟩ hnext⟩
    · exact ⟨_, .later ⟨_, .refl, hv⟩ hn⟩

theorem infinite_sequence (h : T.Inf x) :
    ∃ (a : ℕ → V) (b : ℕ → Bool), a 0 = x ∧
      (∀ i, Leg T (a i) (b i) (a (i+1))) ∧ ∀ i, ∃ j, i ≤ j ∧ b j = true := by
  obtain ⟨I, h₀, hi⟩ := h
  have start : ∀ x, I x → ∃ n, ToMark T I n x := by
    intro x hx
    obtain ⟨_, _, hr, hm, hz⟩ := hi x hx
    exact mark_reach hr hm hz
  let Y := {p : V × ℕ // ToMark T I p.2 p.1}
  have next : ∀ p : Y, ∃ (q : Y) (b : Bool), Leg T p.val.1 b q.val.1 ∧
      (b = true ∨ q.val.2 < p.val.2) := by
    rintro ⟨⟨v, n⟩, hn⟩
    cases hn with
    | now leg hq =>
      obtain ⟨k, hk⟩ := start _ hq
      exact ⟨⟨(_, k), hk⟩, true, leg, .inl rfl⟩
    | later leg hq =>
      exact ⟨⟨(_, _), hq⟩, _, leg, .inr (Nat.lt_succ_self _)⟩
  choose f b hf hdec using next
  obtain ⟨n, hn⟩ := start x h₀
  let a : ℕ → Y := Nat.rec ⟨(x, n), hn⟩ (fun _ p => f p)
  have recur : ∀ k i, (a i).val.2 ≤ k → ∃ j, i ≤ j ∧ b (a j) = true := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rcases hdec (a i) with h | h
      · exact ⟨i, le_rfl, h⟩
      · omega
    | succ k ih =>
      intro i hi
      rcases hdec (a i) with h | h
      · exact ⟨i, le_rfl, h⟩
      · change (a (i+1)).val.2 < (a i).val.2 at h
        obtain ⟨j, hj, hb⟩ := ih (i+1) (by omega)
        exact ⟨j, Nat.le_trans (Nat.le_succ _) hj, hb⟩
  exact ⟨fun i => (a i).val.1, b ∘ a, rfl, fun i => hf (a i), fun i => recur _ i le_rfl⟩

/-- Choose one sequence recursively. Every live prefix satisfies the
invariant, including the last position of a finite schedule. -/
theorem follow {ok : ℕ → V → Prop} {live : ℕ → Prop} {edge : ℕ → V → V → Prop}
    (start : ok 0 x) (next : ∀ i u, ok i u → live i → ∃ v, edge i u v ∧ ok (i+1) v) :
    ∃ us : ℕ → V, us 0 = x ∧ ∀ i, (∀ k < i, live k) →
      ok i (us i) ∧ (live i → edge i (us i) (us (i+1))) := by
  have total : ∀ i u, ∃ v, ok i u → live i → edge i u v ∧ ok (i+1) v := by
    intro i u
    by_cases h : ok i u ∧ live i
    · obtain ⟨v, hv⟩ := next i u h.1 h.2
      exact ⟨v, fun _ _ => hv⟩
    · exact ⟨u, fun a b => (h ⟨a, b⟩).elim⟩
  let us : ℕ → V := Nat.rec x (fun i u => (total i u).choose)
  have inv : ∀ i, (∀ k < i, live k) → ok i (us i) := by
    intro i
    induction i with
    | zero => exact fun _ => start
    | succ i ih =>
      intro hi
      exact ((total i (us i)).choose_spec (ih (fun k hk => hi k (Nat.lt_succ_of_lt hk)))
        (hi i (Nat.lt_succ_self _))).2
  exact ⟨us, rfl, fun i hi => ⟨inv i hi, fun hk => ((total i (us i)).choose_spec (inv i hi) hk).1⟩⟩

end SSA.PoolScripts.Proofs
