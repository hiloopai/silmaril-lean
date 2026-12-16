module

public import Silmaril.SSA.ConcurrentAudit.Variant.Defs
public import Silmaril.SSA.Krishnaswami.Thread.Total.Thms

/-! The first choice branches over arbitrarily high finite countdowns.
See Neel Krishnaswami's *ssa-v2*, concurrent M5 and `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Variant.Proofs

open Nom SepAlg Machine ExecutionComparison.Choice

private theorem data : M.SimHyp coin down choose
    (emptyPart Unit) (emptyPart Unit) (emptyPart Count) emp ∅ :=
  simulation _ _ (by rw [NomSepAlg.supp_emp])

private theorem turn (x : State)
    (ih : ∀ n y, next x n = .inr y → M.TripleTotal (Tree.dagger body y) {emp} (emptyPart Unit)) :
    M.TripleTotal (Tree.dagger body x) {emp} (emptyPart Unit) := by
  rw [Tree.dagger_fix, body, Tree.bind_assoc]
  apply TripleTotal.bind data.hE (fun π f => data.ms π f ()) data.Js data.Is (data.hm ())
  intro n
  rw [Tree.ret_bind]
  cases h : next x n with
  | inl y => exact ⟨Triple.ret data.Is (fun _ mem => mem), fun _ _ _ _ _ =>
      ⟨M.not_diverges_ret, not_blocked_ret'⟩⟩
  | inr y => exact ih n y h

theorem total (x : State) : M.TripleTotal (Tree.dagger body x) {emp} (emptyPart Unit) := by
  have downTotal (n : ℕ) : M.TripleTotal (Tree.dagger body (.inr ⟨n⟩)) {emp} (emptyPart Unit) := by
    induction n with
    | zero => exact turn _ fun _ _ h => by cases h
    | succ n ih => exact turn _ fun _ _ h => Sum.inr.inj h ▸ ih
  cases x with
  | inl u => cases u; exact turn _ fun n _ h => Sum.inr.inj h ▸ downTotal n.val
  | inr n => exact downTotal n.val

private theorem round (x : State) (n : Count) : M.Exits (body x) emp ∅ (next x n) emp := by
  have suppPair : supp (𝔸 := ℕ) (n, (emp : W)) = ∅ :=
    Finset.subset_empty.mp (supp_subset (fun π _ => Prod.ext rfl (NomSepAlg.smul_emp π)))
  have ex : M.Exits (choose ()) emp ∅ n emp := by
    apply (exits_op_iff (a := a .count)).mpr
    refine ⟨inhaleSet (emptyFam .count) emp, rfl, ?_, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
    change Res.mk ∅ (n, (emp : W)) ∈ inhaleSet (emptyFam .count) emp
    exact ⟨n, emp, emp, rfl, join_emp _, by simp [suppPair], by rw [suppPair, Finset.empty_sdiff]⟩
  have fixed (π : FinPerm ℕ) (y : Unit ⊕ State) : π • y = y := by
    rcases y with u | (u | m) <;> rfl
  have hs : FunSupports (↑(∅ : Finset ℕ) : Set ℕ)
      (fun k : Count => Tree.ret (next x k) : Count → Tree S.R (Unit ⊕ State)) :=
    fun π _ k => by rw [Tree.smul_ret, fixed]; rfl
  simpa only [Finset.empty_union, body] using
    ex.bind hs (Finset.disjoint_empty_left _) (Exits.ret _ _)

theorem no_nat_variant (I : ℕ → Set (State × W)) (Q : Set (Unit × W))
    (dec : ∀ x k, M.Triple (body x) {h | (x, h) ∈ I k}
      (sumPost Q {p | ∃ j, j < k ∧ p ∈ I j})) (k : ℕ) :
    (Sum.inl (), emp) ∉ I k := by
  have back {x y : State} {i : ℕ} (mem : (x, emp) ∈ I i) (n : Count)
      (eq : next x n = .inr y) : ∃ j, j < i ∧ (y, emp) ∈ I j := by
    obtain ⟨_, _, h, w, same, _, _, join, post⟩ :=
      ((dec x i) emp mem emp emp (join_emp _)).2 _ _ _ (round x n)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty same.symm).1
    rw [eq, ← join_func join (join_emp h)] at post
    exact post
  have lower (n : ℕ) : ∀ i, (Sum.inr ⟨n⟩, emp) ∈ I i → n ≤ i := by
    induction n with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ n ih =>
      intro i hi
      obtain ⟨j, lt, hj⟩ := back hi ⟨0⟩ rfl
      exact Nat.succ_le_of_lt ((ih j hj).trans_lt lt)
  intro hi
  obtain ⟨j, lt, hj⟩ := back hi ⟨k⟩ rfl
  exact (Nat.not_lt_of_ge (lower k j hj)) lt

end SSA.ConcurrentAudit.Variant.Proofs
