module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
open Core

variable {I : TypeModel} {F : Fragment} {k : Kind} {p : Program F k} {M : Model F}
  {e : Arms F k} (ok : p.Validates M e) (δ : TyEnv 1)
include ok

theorem solves : e.Solves M δ (p.value M δ) := by
  cases p with
  | «repeat» =>
    obtain ⟨hz, hs⟩ := ok δ List.replicate
    constructor
    · intro i; cases (show i = ⟨0, by decide⟩ from Fin.eq_zero i); exact hz.symm
    · intro j
      exact (funext fun x => List.replicate_succ (a := x) (n := j)).trans (hs j).symm
  | generate put =>
    obtain ⟨hz, hs⟩ := ok δ (generate (put.value M δ))
    constructor
    · intro i; cases (show i = ⟨0, by decide⟩ from Fin.eq_zero i); exact hz.symm
    · intro j; exact (hs j).symm
  | square test =>
    obtain ⟨hz, ho, hs⟩ := ok δ (square (predicate M δ test))
    constructor
    · intro i; rcases i with ⟨_|_|j, h⟩
      · exact (funext fun m => funext fun a => funext fun b => square.eq_1 _ m a b).trans hz.symm
      · exact (funext fun m => funext fun a => funext fun b => square.eq_2 _ m a b).trans ho.symm
      · change j + 2 < 2 at h; omega
    · intro j
      exact (funext fun m => funext fun a => funext fun b => square.eq_3 _ m a b j).trans (hs j).symm

theorem unique {f g : Val δ k.type} (hf : e.Solves M δ f) (hg : e.Solves M δ g) : f = g := by
  cases p with
  | «repeat» =>
    funext n
    induction n with
    | zero =>
      exact ((hf.1 _).trans (ok δ f).1).trans ((hg.1 _).trans (ok δ g).1).symm
    | succ j ih =>
      have h := (hf.2 j).trans ((ok δ f).2 j)
      rw [ih] at h
      exact h.trans ((hg.2 j).trans ((ok δ g).2 j)).symm
  | generate put =>
    funext mk n
    induction n with
    | zero =>
      exact congrFun (((hf.1 _).trans (ok δ f).1).trans ((hg.1 _).trans (ok δ g).1).symm) mk
    | succ j ih =>
      exact (congrFun ((hf.2 j).trans ((ok δ f).2 j)) mk).trans
        ((congrArg (put.value M δ (mk j)) ih).trans (congrFun ((hg.2 j).trans ((ok δ g).2 j)) mk).symm)
  | square test =>
    have same (n : Nat) : Kind.square.pin n f = Kind.square.pin n g := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        match n with
        | 0 => exact ((hf.1 _).trans (ok δ f).1).trans ((hg.1 _).trans (ok δ g).1).symm
        | 1 => exact ((hf.1 _).trans (ok δ f).2.1).trans ((hg.1 _).trans (ok δ g).2.1).symm
        | j + 2 =>
          have smaller := ih ((j + 2) / 2) (Nat.div_lt_self (by omega) (by decide))
          refine ((hf.2 j).trans ((ok δ f).2.2 j)).trans (Eq.trans ?_ ((hg.2 j).trans ((ok δ g).2.2 j)).symm)
          funext m a b
          exact congrFun (congrFun (congrFun smaller m) _) _
    funext m a b n
    exact congrFun (congrFun (congrFun (same n) m) a) b

omit ok

theorem square_eq_pow {α : Type} [Monoid α] (test : Nat → Bool)
    (even : ∀ n, 2 ≤ n → (test n = true ↔ n % 2 = 0)) (a b : α) (n : Nat) :
    square test (· * ·) a b n = a * b ^ n := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    match n with
    | 0 => rw [square.eq_1, pow_zero, mul_one]
    | 1 => rw [square.eq_2, pow_one]
    | j + 2 =>
      rw [square.eq_3, ih ((j + 2) / 2) (Nat.div_lt_self (by omega) (by decide)), ← pow_two, ← pow_mul]
      by_cases h : test (j + 2) = true
      · have e := (even (j + 2) (by omega)).mp h
        rw [ite_eq_left h, show 2 * ((j + 2) / 2) = j + 2 by omega]
      · have e := mt (even (j + 2) (by omega)).mpr h
        rw [ite_eq_right h, mul_assoc, ← pow_succ', show 2 * ((j + 2) / 2) + 1 = j + 2 by omega]

end Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
