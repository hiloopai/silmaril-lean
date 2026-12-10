module

public import Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness.Fresh
public import Mathlib.Basic.Countable.Defs

/-! Construct a complete consistent theory with a named counterexample to each rejected universal. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

open Silmaril.Logic.Institution.Examples.UFOL
open Silmaril.Consequence.FirstOrder

variable {S : Signature} {k l m : ℕ}

/-- Only the operations needed by the term model. -/
structure Theory (S : Signature) (k : ℕ) where
  mem : Formula S k → Prop
  tt : mem .tt
  neg (p) : mem (.not p) ↔ ¬ mem p
  conj (p q) : mem (.and p q) ↔ mem p ∧ mem q
  all (p) : mem (.all p) ↔ ∀ a, mem (p.inst a)
  refl (t) : mem (.eq t t)
  subst {s t} (p : Formula S (k + 1)) : mem (.eq s t) → mem (p.inst s) → mem (p.inst t)

variable [∀ n, DecidableEq (S.Op n)] [∀ n, DecidableEq (S.Rel n)]

private def Consistent (g : List (Formula S k)) := ¬ Proves g (.not .tt)

variable {g : List (Formula S k)} {a : Formula S k}

private theorem reject (hn : ¬ Proves g a) : Consistent (.not a :: g) :=
  fun h => hn (dne (negI tt h))

private theorem excludes (h : Consistent g) (hn : Proves g (.not a)) : ¬ Proves g a :=
  fun ha => h (negE ha hn)

private def Settled (g : List (Formula S k)) (a : Formula S k) :=
  Proves g a ∨ (Proves g (.not a) ∧ ∀ p, a = .all p → ∃ t, Proves g (.not (p.inst t)))

variable [Infinite (S.Op 0)]

private theorem extend (hg : Consistent g) (a : Formula S k) :
    ∃ d, g ⊆ d ∧ Consistent d ∧ Settled d a := by
  by_cases ha : Proves g a
  · exact ⟨g, by simp, hg, .inl ha⟩
  have hc := reject ha
  by_cases hu : ∃ p, a = .all p
  · obtain ⟨p, rfl⟩ := hu
    obtain ⟨t, ht⟩ := fresh_instance (excludes hc (hyp (.head _)))
    refine ⟨.not (p.inst t) :: .not (.all p) :: g, by simp, reject ht, .inr ⟨hyp (by simp), ?_⟩⟩
    intro q he
    cases Formula.all.inj he
    exact ⟨t, hyp (.head _)⟩
  · exact ⟨.not a :: g, by simp, hc, .inr ⟨hyp (.head _), fun p he => (hu ⟨p, he⟩).elim⟩⟩

private abbrev Stage (S : Signature) [∀ n, DecidableEq (S.Op n)] [∀ n, DecidableEq (S.Rel n)] (k : ℕ) :=
  {g : List (Formula S k) // Consistent g}

private noncomputable def next (s : Stage S k) (p : Formula S k) : Stage S k :=
  ⟨(extend s.2 p).choose, (extend s.2 p).choose_spec.2.1⟩

private noncomputable def stages (s : Stage S k) (e : ℕ → Formula S k) : ℕ → Stage S k
  | 0 => s
  | n + 1 => next (stages s e n) (e n)

private theorem increasing (s : Stage S k) (e : ℕ → Formula S k) {n m : ℕ} (h : n ≤ m) :
    (stages s e n).1 ⊆ (stages s e m).1 := by
  induction m, h using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ m _ ih =>
    exact fun _ hx => (extend (stages s e m).2 (e m)).choose_spec.1 (ih hx)

theorem saturate [Countable (Formula S k)] (hn : ¬ Proves g a) :
    ∃ T : Theory S k, (∀ p ∈ g, T.mem p) ∧ ¬ T.mem a := by
  have : Nonempty (Formula S k) := ⟨.tt⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Formula S k)
  let s : Stage S k := ⟨_, reject hn⟩
  let d := stages s e
  let mem (p : Formula S k) := ∃ n, Proves (d n).1 p
  have join {p q} (hp : mem p) (hq : mem q) : ∃ n, Proves (d n).1 p ∧ Proves (d n).1 q := by
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hq
    exact ⟨max i j, weak (increasing s e (le_max_left ..)) hi, weak (increasing s e (le_max_right ..)) hj⟩
  have excl {p} (hp : mem (.not p)) : ¬ mem p := by
    intro h
    obtain ⟨i, hi, hj⟩ := join hp h
    exact excludes (d i).2 hi hj
  have decideAt (p) : ∃ n, Settled (d n).1 p := by
    obtain ⟨i, rfl⟩ := he p
    exact ⟨i + 1, (extend (d i).2 (e i)).choose_spec.2.2⟩
  have neg (p) : mem (.not p) ↔ ¬ mem p := by
    refine ⟨excl, fun h => ?_⟩
    obtain ⟨i, hp | hp⟩ := decideAt p
    · exact (h ⟨i, hp⟩).elim
    · exact ⟨i, hp.1⟩
  have conj (p q) : mem (.and p q) ↔ mem p ∧ mem q := by
    constructor
    · rintro ⟨i, h⟩
      exact ⟨⟨i, andL h⟩, ⟨i, andR h⟩⟩
    · rintro ⟨hp, hq⟩
      obtain ⟨i, hi, hj⟩ := join hp hq
      exact ⟨i, andI hi hj⟩
  have all (p) : mem (.all p) ↔ ∀ t, mem (p.inst t) := by
    constructor
    · rintro ⟨i, h⟩ t
      exact ⟨i, spec t h⟩
    · intro h
      obtain ⟨i, hp | hp⟩ := decideAt (.all p)
      · exact ⟨i, hp⟩
      · obtain ⟨t, ht⟩ := hp.2 p rfl
        exact (excl ⟨i, ht⟩ (h t)).elim
  have eq {u v} (p : Formula S (k + 1)) (heq : mem (.eq u v)) (hp : mem (p.inst u)) :
      mem (p.inst v) := by
    obtain ⟨i, hi, hj⟩ := join heq hp
    exact ⟨i, eqE p hi hj⟩
  exact ⟨⟨mem, ⟨0, tt⟩, neg, conj, all, fun t => ⟨0, refl t⟩, eq⟩,
    fun _ hp => ⟨0, hyp (.tail _ hp)⟩, excl ⟨0, hyp (.head _)⟩⟩

end Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness
