module

public import Silmaril.SSA.Refinement.Uniform.HistoryRuns.Defs

/-! The reader tests the actual name in a link. Allocation also has infinitely many ranked outcomes. -/

public section

namespace SSA.Refinement.Uniform.HistoryRuns.Proofs
open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit extendsMap)
open scoped ProdAlg PoolTraces.Uniformity

theorem link_fits {a b : ℤ} (ne : b ≠ a) (prev next : ℤ) (checkBoth : Bool) :
    (∃ w, Join (ticket b (1, .inr next)) (linkFrame a prev checkBoth) w) ↔
      (checkBoth = true → next = a) := by
  constructor
  · rintro ⟨w, hj⟩ rfl
    have rd : w.val.2.2.n = 2 := hj.2.2.2.symm
    exact w.property.2 a b 0 (.inr prev) (.inr next) (by omega)
      (extendsMap (join_comm hj).1 (FMap.val_single_self ..))
      (extendsMap hj.1 (FMap.val_single_self ..))
  intro same
  let g := linkFrame a prev checkBoth
  let l := g.val.1.insert b ⟨(1, .inr next)⟩
  have entries (k : ℤ) (v : Credit) (h : l.val k = some ⟨v⟩) :
      k = a ∧ v = (0, .inr prev) ∨ k = b ∧ v = (1, .inr next) := by
    by_cases eq : k = b
    · subst k
      dsimp only [l] at h
      rw [FMap.val_insert_self] at h
      exact .inr ⟨rfl, congrArg Excl.val (Option.some.inj h.symm)⟩
    dsimp only [l, g, linkFrame] at h
    rw [FMap.val_insert_of_ne _ eq] at h
    by_cases hit : k = a
    · subst k
      rw [FMap.val_single_self] at h
      exact .inl ⟨rfl, congrArg Excl.val (Option.some.inj h.symm)⟩
    rw [FMap.val_single_of_ne hit] at h
    cases h
  have good : Checked (l, g.val.2) := by
    refine ⟨g.property.1, ?_⟩
    intro k z i x y lt hx hy
    cases checkBoth with
    | false =>
      change i + 1 < 1 at lt
      omega
    | true =>
      change i + 1 < 2 at lt
      have : i = 0 := by omega
      subst i
      have l₀ := entries k (0, x) hx
      have l₁ := entries z (1, y) hy
      simp only [Prod.mk.injEq, zero_ne_one, one_ne_zero, true_and, false_and, and_false,
        or_false, false_or] at l₀ l₁
      rw [l₀.1, l₀.2, l₁.2]
      exact same rfl
  have out : b ∉ g.val.1.dom := by
    change b ∉ ({a} : Finset ℤ)
    simpa using ne
  refine ⟨⟨(l, g.val.2), good⟩, join_comm (FMap.join_single_of_not_mem out), ?_⟩
  exact ⟨⟨.inl rfl, Nat.zero_add _⟩, ⟨.inl rfl, Nat.zero_add _⟩⟩

private theorem supp_writer (i : ℕ) : supp (𝔸 := ℤ) (writer i) = ∅ :=
  Finset.subset_empty.mp (supp_subset fun π _ => Subtype.ext (Prod.ext (NomSepAlg.smul_emp π) rfl))

theorem link_outcome {a b : ℤ} (ne : b ≠ a) (i : ℕ) :
    Res.mk {b} (b, writer (i + 1) (FMap.single b ⟨(i, .inr a)⟩)) ∈ outcomes (.inr a) (writer i) := by
  refine ⟨i, b, .inr a, _, rfl, ?_, by simp [supp_writer], ⟨rfl, ?_⟩, rfl⟩
  · simpa [supp_inr, supp_name] using ne
  exact ⟨join_emp _, ⟨.inl rfl, Nat.zero_add _⟩, ⟨.inl rfl, rfl⟩⟩

private def outcome (i : ℕ) (r : Rank) : Res ℤ (ℤ × World) :=
  Res.mk {0} (0, writer (i + 1) (FMap.single 0 ⟨(i, .inl r)⟩))

private theorem outcome_mem (i : ℕ) (r : Rank) :
    outcome i r ∈ outcomes (.inl ()) (writer i) := by
  have hs : supp (𝔸 := ℤ) (Sum.inl () : Unit ⊕ ℤ) = ∅ := Finset.subset_empty.mp (supp_subset fun _ _ => rfl)
  refine ⟨i, 0, .inl r, _, trivial, by simp [hs], by simp [supp_writer], ⟨rfl, ?_⟩, rfl⟩
  exact ⟨join_emp _, ⟨.inl rfl, Nat.zero_add _⟩, ⟨.inl rfl, rfl⟩⟩

private theorem outcome_injective (i : ℕ) : Function.Injective (outcome i) := by
  intro x y eq
  obtain ⟨π, hp, _⟩ := Res.mk_eq_mk.mp eq
  obtain ⟨key, whole⟩ := Prod.mk.inj hp
  have same := congrArg (fun w : World => w.val.1) whole
  change π • (FMap.single 0 ⟨(i, .inl x)⟩ : Ledger) = FMap.single 0 ⟨(i, .inl y)⟩ at same
  rw [FMap.smul_single, show π (0 : ℤ) = 0 from key] at same
  have v := congrArg (fun l : Ledger => l.val 0) same
  simp only [FMap.val_single_self] at v
  exact Sum.inl.inj (congrArg (fun l => l.val.2) (Option.some.inj v))

-- Encode n by the position of the unique non-leaf child. Renaming
-- the bound allocation key does not change a rank.
private def marker (n : ℕ) : Rank :=
  .branch (fun j => if j = n then .branch (fun _ => .leaf) else .leaf)

private theorem marker_injective : Function.Injective marker := by
  intro j k eq
  by_contra ne
  have h := congrFun (Rank.branch.inj eq) j
  simp [ne] at h

theorem infinite_choices (i : ℕ) : (outcomes (.inl ()) (writer i)).Infinite :=
  (Set.infinite_range_of_injective ((outcome_injective i).comp marker_injective)).mono
    (by rintro _ ⟨n, rfl⟩; exact outcome_mem i (marker n))

end SSA.Refinement.Uniform.HistoryRuns.Proofs
