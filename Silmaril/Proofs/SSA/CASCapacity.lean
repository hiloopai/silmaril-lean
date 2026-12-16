module

public import Silmaril.SSA.CASCapacity.Defs
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Resource bounds for Neel Krishnaswami's atomic counter instance

Independent proofs of `notes/concurrent/ra/cas.md` §7.5 in *ssa-v2*
at `5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
-/

public section
namespace SSA.CASCapacity.Proofs

open SepAlg RAV.Atomic.Counting
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

open RAV.Atomic (atTok_join atTok_split acell bitAt_excl ptsTo_excl)

private theorem regroup {W : Type} [SepAlg W] {a b c d ab cd p : W}
    (h : Join ab cd p) (h₁ : Join a b ab) (h₂ : Join c d cd) :
    ∃ ac bd, Join ac bd p ∧ Join a c ac ∧ Join b d bd := by
  obtain ⟨bcd, hb, ha⟩ := join_assoc h₁ h
  obtain ⟨bd, hd, hc⟩ := join_assoc h₂ (join_comm hb)
  obtain ⟨ac, hac, hp⟩ := join_assoc' ha hc
  exact ⟨ac, bd, hp, hac, join_comm hd⟩

theorem copies_star (J K : IFml A) (n : ℕ) (V : RA.View A) :
    isem (copies (.star J K) n) V = isem (.star (copies J n) (copies K n)) V := by
  induction n with
  | zero =>
    apply Set.Subset.antisymm
    · rintro _ rfl
      exact ⟨emp, emp, join_emp emp, rfl, rfl⟩
    · rintro _ ⟨_, _, hj, rfl, rfl⟩
      exact join_func hj (join_emp emp)
  | succ n ih =>
    apply Set.Subset.antisymm
    · rintro p ⟨ab, cd, h, ⟨a, b, h₁, ha, hb⟩, hr⟩
      obtain ⟨c, d, h₂, hc, hd⟩ := ih ▸ hr
      obtain ⟨ac, bd, hp, hac, hbd⟩ := regroup h h₁ h₂
      exact ⟨ac, bd, hp, ⟨a, c, hac, ha, hc⟩, b, d, hbd, hb, hd⟩
    · rintro p ⟨ac, bd, h, ⟨a, c, h₁, ha, hc⟩, b, d, h₂, hb, hd⟩
      obtain ⟨ab, cd, hp, hab, hcd⟩ := regroup h h₁ h₂
      exact ⟨ab, cd, hp, ⟨a, b, hab, ha, hb⟩, ih.symm ▸ ⟨c, d, hcd, hc, hd⟩⟩

theorem copies_token (q : ℚ) (k : A) (Q : IFam A) {n : ℕ} (hn : 0 < n) (V : RA.View A) :
    isem (copies (.tok q k Q) n) V = isem (.tok ((n : ℚ) * q) k Q) V := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      rw [show ((0 + 1 : ℕ) : ℚ) * q = q by simp]
      apply Set.Subset.antisymm
      · rintro p ⟨a, b, hj, ha, rfl⟩
        rwa [join_func hj (join_emp a)]
      · exact fun p hp => ⟨p, emp, join_emp p, hp, rfl⟩
    · have hn' : 0 < n := Nat.pos_of_ne_zero h0
      have hs : ((n + 1 : ℕ) : ℚ) * q = q + (n : ℚ) * q := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      rw [hs]
      apply Set.Subset.antisymm
      · rintro p ⟨a, b, hj, ha, hb⟩
        rw [ih hn'] at hb
        exact atTok_join ⟨a, b, hj, ha, hb⟩
      · intro p hp
        have hprod : 0 < ((n + 1 : ℕ) : ℚ) * q := by
          obtain ⟨c, he, _⟩ := hp
          rw [hs, ← he]
          exact c.pos
        have hq : 0 < q := pos_of_mul_pos_right hprod (Nat.cast_nonneg _)
        obtain ⟨a, b, hj, ha, hb⟩ := atTok_split hq (mul_pos (Nat.cast_pos.mpr hn') hq) hp
        exact ⟨a, b, hj, ha, (ih hn').symm ▸ hb⟩

theorem token_iff (q : ℚ) (k : A) (Q : IFam A) (n : ℕ) (V : RA.View A) :
    (isem (copies (.tok q k Q) n) V).Nonempty ↔ n = 0 ∨ (0 < q ∧ (n : ℚ) * q ≤ 1) := by
  by_cases h : n = 0
  · subst n
    exact ⟨fun _ => .inl rfl, fun _ => ⟨emp, rfl⟩⟩
  have hn := Nat.pos_of_ne_zero h
  rw [copies_token q k Q hn V]
  constructor
  · rintro ⟨p, c, he, _⟩
    have hp : 0 < (n : ℚ) * q := he ▸ c.pos
    exact .inr ⟨pos_of_mul_pos_right hp (Nat.cast_nonneg _), he ▸ c.le⟩
  · rintro (hz | ⟨hq, hle⟩)
    · exact (h hz).elim
    · let c : ACell (IFam A) := ⟨_, Q, 0, mul_pos (Nat.cast_pos.mpr hn) hq, hle⟩
      exact ⟨acell (IFml A) k c, c, rfl, rfl, Nat.zero_le _, rfl⟩

theorem quarters (k : A) (Q : IFam A) (n : ℕ) (V : RA.View A) :
    (isem (copies (.tok (1 / 4) k Q) n) V).Nonempty ↔ n ≤ 4 := by
  rw [token_iff]
  have h : (n : ℚ) ≤ 4 ↔ n ≤ 4 := Nat.cast_le
  constructor
  · rintro (rfl | ⟨_, hn⟩)
    · omega
    · exact h.mp (by linarith)
  · intro hn
    exact .inr ⟨by norm_num, by linarith [h.mpr hn]⟩

private theorem exclusive {J : IFml A}
    (h : ∀ (V : RA.View A) a b p, a ∈ isem J V → b ∈ isem J V → ¬ Join a b p) :
    Bounded J := by
  refine ⟨2, fun n hn V => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨a, _, hj, ha, b, _, hk, hb, _⟩
  obtain ⟨ab, hab, _⟩ := join_assoc' hj hk
  exact h V a b ab ha hb hab

private theorem bounded_token (q : ℚ) (k : A) (Q : IFam A) : Bounded (.tok q k Q) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / q)
  refine ⟨m + 1, fun n hn V => Set.not_nonempty_iff_eq_empty.mp ?_⟩
  rw [token_iff]
  rintro (hz | ⟨hq, hle⟩)
  · omega
  · have hmn : (m : ℚ) ≤ n := Nat.cast_le.mpr (by omega)
    exact (not_le_of_gt ((div_lt_iff₀ hq).mp (hm.trans_le hmn))) hle

private theorem star_emp {J K : IFml A} {V : RA.View A}
    (hj : isem J V = {emp}) (hk : isem K V = {emp}) :
    isem (.star J K) V = {emp} := by
  apply Set.Subset.antisymm
  · rintro p ⟨a, b, h, ha, hb⟩
    rw [hj] at ha
    obtain rfl : a = emp := ha
    rw [hk] at hb
    obtain rfl : b = emp := hb
    exact join_func h (join_emp emp)
  · rintro p rfl
    exact ⟨emp, emp, join_emp emp, hj.symm ▸ rfl, hk.symm ▸ rfl⟩

private theorem classify (J : IFml A) : (∀ V, isem J V = {emp}) ∨ Bounded J := by
  induction J with
  | emp => exact .inl (fun _ => rfl)
  | bot => exact .inr (exclusive fun _ _ _ _ ha => ha.elim)
  | bit _ => exact .inr (exclusive fun _ _ _ _ ha hb => bitAt_excl ha hb)
  | pts _ _ => exact .inr (exclusive fun _ _ _ _ ha hb => ptsTo_excl ha hb)
  | tok q k Q => exact .inr (bounded_token q k Q)
  | star J K ihJ ihK =>
    rcases ihJ with hJ | ⟨m, hm⟩
    · rcases ihK with hK | ⟨m, hm⟩
      · exact .inl (fun V => star_emp (hJ V) (hK V))
      · refine .inr ⟨m, fun n hn V => ?_⟩
        rw [copies_star]
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro p ⟨a, b, _, _, hb⟩
        rw [hm n hn V] at hb
        exact hb
    · refine .inr ⟨m, fun n hn V => ?_⟩
      rw [copies_star]
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨a, b, _, ha, _⟩
      rw [hm n hn V] at ha
      exact ha

theorem bounded_iff (J : IFml A) (V : RA.View A) :
    Bounded J ↔ isem J V ≠ {emp} := by
  constructor
  · rintro ⟨N, h⟩ hj
    have he : ∀ n, isem (copies J n) V = {emp} := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact star_emp hj ih
    have hn := h N le_rfl V
    rw [he N] at hn
    exact Set.singleton_ne_empty _ hn
  · intro h
    rcases classify J with e | b
    · exact (h (e V)).elim
    · exact b

theorem empty_product (A : Type) [DecidableEq A] [Infinite A] :
    IFml.star (.emp : IFml A) .emp ≠ .emp ∧ ¬ Bounded (.star (.emp : IFml A) .emp) := by
  constructor
  · intro h
    cases h
  intro h
  exact ((bounded_iff _ (RA.View.zero : RA.View A)).mp h) (star_emp rfl rfl)

end SSA.CASCapacity.Proofs
