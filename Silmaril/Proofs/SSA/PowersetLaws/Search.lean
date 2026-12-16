module

public import Silmaril.SSA.PowersetLaws.Defs

/-! # The integer search template computes the halting predicate -/

public section

namespace Silmaril.SSA.PowersetLaws.Proofs

open _root_.SSA AssertionPowerset Silmaril.Relational.UB
open Nat.Partrec (Code)

private theorem numeral_val {Γ : Ctx integers.sig} (γ : integers.spec.Env Γ) (n : ℕ) :
    integers.spec.interp.interpP (numeral (Γ := Γ) n) γ = (n : ℤ) := by
  induction n with
  | zero => simp only [numeral, Interp.interpP]; rfl
  | succ n ih =>
    simp only [numeral, Interp.interpP]
    change (show ℤ from integers.spec.interp.interpP (numeral (Γ := Γ) n) γ) + 1 = ↑(n+1)
    rw [ih]
    exact (Int.natCast_add n 1).symm

private def step (n : ℕ) (x j : ℤ) : Beh integers.State (PUnit ⊕ ℤ) :=
  ret (probe n x j)

private theorem round_val (n : ℕ) (x : ℤ) :
    integers.spec.run (round n) (.unit, x) = step n x := by
  funext j
  let γ : integers.spec.Env [intTy, intTy] := ((.unit, x), j)
  change (integers.spec.eval (L := .prod Exit (.arr intTy)) (.case _ _ _) γ .unit).1 = step n x j
  rw [Spec.eval_case]
  simp only [Interp.interpP]
  change (Sum.elim _ _ (probe (integers.spec.interp.interpP (numeral (Γ := [intTy, intTy]) n) γ) x j) :
    integers.spec.Result (.prod Exit (.arr intTy))).1 = step n x j
  rw [numeral_val]
  unfold step
  cases probe n x j with
  | inl a => rfl
  | inr a =>
    change ret (Sum.inr (integers.spec.interp.interpP
      (.var .z : Tm integers.sig .pure [intTy, intTy, intTy] intTy) (γ, a))) = _
    simp only [Interp.interpP]
    rfl

private theorem search_val (n : ℕ) (x : ℤ) :
    integers.spec.run (search n) (.unit, x) .unit = dagger (step n x) 0 := by
  change (integers.spec.eval (L := Exit) (.fix .stoup (round n)) (.unit, x)
    (integers.spec.interp.interpP (numeral (Γ := [intTy]) 0) (.unit, x))).1 = _
  rw [numeral_val, Spec.eval_fix, round_val]
  exact seq_ret _

private theorem hit (n : ℕ) (x : ℤ) (j k : ℕ)
    (h : ((Denumerable.ofNat Code n).evaln (j + k) x.toNat).isSome) :
    dagger (step n x) (j : ℤ) = ret .unit := by
  induction k generalizing j with
  | zero =>
    rw [dagger_fix, step, ret_seq]
    simp [probe, show ((Denumerable.ofNat Code n).evaln j x.toNat).isSome from h]
  | succ k ih =>
    rw [dagger_fix, step, ret_seq]
    by_cases e : ((Denumerable.ofNat Code n).evaln j x.toNat).isSome
    · simp [probe, e]
    · have later := ih (j + 1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h)
      simpa [probe, e] using later

theorem halts {n : ℕ} {x : ℤ} (h : ((Denumerable.ofNat Code n).eval x.toNat).Dom) :
    integers.spec.run (search n) (.unit, x) .unit = ret .unit := by
  obtain ⟨k, hk⟩ := (AssertionCompleteness.bounded_iff _ _).mp h
  rw [search_val]
  exact hit n x 0 k (by simpa using hk)

theorem diverges {n : ℕ} {x : ℤ} (h : ¬ ((Denumerable.ofNat Code n).eval x.toNat).Dom) :
    integers.spec.run (search n) (.unit, x) .unit = ⊥ := by
  rw [search_val]
  apply bot_unique
  refine dagger_le (step n x) (fun _ => ⊥) ?_ 0
  intro j
  have e : ¬ ((Denumerable.ofNat Code n).evaln j.toNat x.toNat).isSome :=
    fun hj => h ((AssertionCompleteness.bounded_iff _ _).mpr ⟨_, hj⟩)
  simp [step, ret_seq, probe, e]

theorem valid_iff (n : ℕ) : Valid n ↔ ∀ i, ((Denumerable.ofNat Code n).eval i).Dom := by
  constructor
  · intro h i
    by_contra no
    let a : integers.State := SepAlg.emp
    have eq := (h (.unit, (i : ℤ)) .unit).2.2 a trivial a a (SepAlg.join_emp _)
    rw [diverges (x := (i : ℤ)) no] at eq
    change ⊥ = Catastrophic.pure (PUnit.unit, a) at eq
    have test : Catastrophic.wp (fun _ => False) (Catastrophic.pure (PUnit.unit, a)) := by
      rw [← eq]
      exact Catastrophic.wp_bot
    exact (Catastrophic.wp_pure _).mp test
  · rintro h ⟨⟨⟩, x⟩ ⟨⟩
    rw [halts (h _)]
    exact ⟨triple_ret (fun _ => Set.univ) _, triple_ret (fun _ => Set.univ) _, fun _ _ _ _ _ => rfl⟩

theorem valid_iff_bare (n : ℕ) : Valid n ↔ BareValid n := by
  constructor
  · intro h γ x
    have e : integers.spec.run (search n) γ x = integers.spec.run jump γ x :=
      funext fun w => (h γ x).2.2 w trivial SepAlg.emp w (SepAlg.join_emp _)
    rw [e]
    have ht : Set.univ ⊆ raw (integers.spec.run jump γ x) (fun _ => Set.univ) :=
      fun _ _ => (Catastrophic.wp_pure _).mpr trivial
    exact ⟨ht, ht, fun _ _ => rfl⟩
  · intro h γ x
    have e : integers.spec.run (search n) γ x = integers.spec.run jump γ x :=
      funext fun w => (h γ x).agrees (Set.mem_univ w)
    rw [e]
    exact ⟨triple_ret (fun _ => Set.univ) _, triple_ret (fun _ => Set.univ) _, fun _ _ _ _ _ => rfl⟩

end Silmaril.SSA.PowersetLaws.Proofs
