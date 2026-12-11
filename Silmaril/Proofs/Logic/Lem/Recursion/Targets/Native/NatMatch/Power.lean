module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
variable {α β : Type} (s t : Nat → Bool)

theorem square_related (R : α → β → Prop) (m : α → α → α) (u : β → β → β)
    (test : ∀ n, 2 ≤ n → s n = t n)
    (op : ∀ {x y x' y'}, R x x' → R y y' → R (m x y) (u x' y'))
    {a b : α} {a' b' : β} (ha : R a a') (hb : R b b') (n : Nat) :
    R (square s m a b n) (square t u a' b' n) := by
  induction n using Nat.strongRecOn generalizing a b a' b' with
  | ind n ih =>
    match n with
    | 0 => rw [square.eq_1, square.eq_1]; exact ha
    | 1 => rw [square.eq_2, square.eq_2]; exact op ha hb
    | j + 2 =>
      simp only [square.eq_3, test (j + 2) (by omega)]
      apply ih _ (Nat.div_lt_self (by omega) (by decide)) _ (op hb hb)
      by_cases h : t (j + 2) = true
      · simpa only [ite_eq_left h] using ha
      · simpa only [ite_eq_right h] using op ha hb

private theorem injective (p : α ≃ α) (b : α) (n : Nat) :
    Function.Injective (fun a => square s (fun x _ => p x) a b n) := by
  induction n using Nat.strongRecOn generalizing b with
  | ind n ih =>
    intro x y h
    dsimp only at h
    match n with
    | 0 => simpa only [square.eq_1] using h
    | 1 => exact p.injective (by simpa only [square.eq_2] using h)
    | j + 2 =>
      simp only [square.eq_3] at h
      have prev := ih ((j + 2) / 2) (Nat.div_lt_self (by omega) (by decide)) (p b) h
      split at prev
      · exact prev
      · exact p.injective prev

theorem square_eq_iff :
    @square α s = @square α t ↔ Subsingleton α ∨ ∀ n, 2 ≤ n → s n = t n := by
  classical
  constructor
  · intro eq
    by_cases h : Subsingleton α
    · exact .inl h
    right
    obtain ⟨x, y, ne⟩ := not_subsingleton_iff_nontrivial.mp h
    let p := Equiv.swap x y
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have h := congrFun (congrFun (congrFun (congrFun eq (fun a _ => p a)) x) x) (j + 2)
    rw [square.eq_3, square.eq_3, eq] at h
    have prev := injective t p (p x) ((j + 2) / 2) h
    dsimp only [p] at prev
    rw [Equiv.swap_apply_left] at prev
    cases hs : s (j + 2) <;> cases ht : t (j + 2) <;> simp_all
  · rintro (h|h)
    · let _ := h
      exact Subsingleton.elim _ _
    · funext m a b n
      exact square_related s t Eq m m h (fun hx hy => congrArg₂ m hx hy) rfl rfl n

end Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
