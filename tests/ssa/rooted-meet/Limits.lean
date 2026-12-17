module

import Silmaril.SSA.RootedMeet.Thms
import Silmaril.SSA.RecordBasis.Example.Thms
import Silmaril.SSA.EntryRetractions.Thms

/-! Limits of the two-edge reduction for Neel Krishnaswami's label meet.
These concern domains of equations. None is an independence theorem. -/

namespace SSA.RootedMeet.Limits
open Ref Nom SSA.Std SepAlg RecordBasis RecordObstruction
open Relation (ReflTransGen)

local notation "C" => RecordBasis.Example.cell

/-- The two original unrooted cell predicates pass through the reduction unchanged. -/
theorem unrooted :
    twoStep (basis ((C 0).or (C 1))) (C 0) = (C 0).or (C 1) := by
  rw [← unknown_loc, ← core_eq_twoStep (oneName_loc _)]
  exact core_eq (RecordBasis.Example.cells_reduced Nat.zero_ne_one)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

private theorem uniform_basis {D : Assn (model N) Γ} (k : ℕ)
    (n : ∀ δ w, w ∈ D.sat δ → w.dom.card = k) :
    basis D = D := by
  apply Assn.ext
  intro δ
  ext w
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rintro ⟨a, b, ha, ⟨_, ne⟩, j⟩
  have count := n _ _ h
  rw [Heap.join_dom j, Finset.card_union_of_disjoint j.1, n _ _ ha] at count
  have empty : b.dom = ∅ := Finset.card_eq_zero.mp (Nat.add_left_cancel (count.trans (Nat.add_zero k).symm))
  apply ne
  exact Heap.ext_val (funext fun i => Heap.val_eq_none (by simp [empty]))

namespace Sharp

abbrev Loc : sig.Ty := .base .loc
abbrev left : Heap ℕ := Heap.single 0 (.num 0)
abbrev right : Heap ℕ := Heap.single 0 (.num 1)
abbrev middle : Heap ℕ := Heap.single 1 (.num 0)

/-- The right-hand predicate is confined to the root. -/
def pinned : Assn (model ℕ) [Loc] where
  sat δ := {Heap.single δ.2 (.num 1)}
  smul_mem π _ _ h := by
    obtain rfl := Set.mem_singleton_iff.mp h
    exact Set.mem_singleton_iff.mpr (Heap.smul_single ..)

abbrev freeZero := RecordBasis.Example.cell 0

def arg : (model ℕ).env [Loc] := ((), 0)

theorem not_adjacent : ¬ Compatible left right := by
  intro c
  have bad := compatible_iff.mp c 0 (by simp [left]) (by simp [right])
  simp [left, right, Heap.single_val] at bad

theorem via_middle : Compatible left middle ∧ Compatible middle right := by
  constructor <;> apply compatible_iff.mpr <;> simp [left, right, middle]

theorem right_only : right ∉ freeZero.sat arg := by
  rintro ⟨a, eq⟩
  have bad := congrArg (fun h : Heap ℕ => h.val 0) eq
  by_cases same : 0 = a
  · subst a; simp [right, Heap.single_val] at bad
  · simp [right, Heap.single_val, same] at bad

theorem no_one : ¬ ∃ q ∈ pinned.sat arg, Compatible left q := by
  rintro ⟨q, rfl, c⟩
  exact not_adjacent c

theorem minimal : basis (freeZero.or pinned) = freeZero.or pinned := by
  apply uniform_basis 1
  rintro δ w (⟨a, rfl⟩ | rfl) <;> simp

theorem sharp : left ∈ (core freeZero pinned).sat arg ∧
    ¬ ∃ q ∈ pinned.sat arg, Compatible left q := by
  refine ⟨?_, no_one⟩
  rw [core_eq_twoStep (oneName_loc _), unknown_loc, minimal]
  have hl : left ∈ freeZero.sat arg := ⟨0, rfl⟩
  have hm : middle ∈ freeZero.sat arg := ⟨1, rfl⟩
  have hr : right ∈ pinned.sat arg := rfl
  exact ⟨middle, right, ⟨.inl hl, .inl hm, via_middle.1⟩, ⟨.inl hm, .inr hr, via_middle.2⟩,
    iff_of_true hl right_only⟩
end Sharp

namespace Two

abbrev Pair : sig.Ty := .prod (.base .loc) (.base .loc)
def input : (model ℕ).env [Pair] := ((), (0, 1))

def domain : Assn (model ℕ) [Pair] where
  sat δ := {w | w.dom.card = 2 ∧ (δ.2.1 ∈ w.dom ∨ δ.2.2 ∈ w.dom)}
  smul_mem π δ w h := by
    change (π • w).dom.card = 2 ∧ (π δ.2.1 ∈ (π • w).dom ∨ π δ.2.2 ∈ (π • w).dom)
    simp only [Heap.smul_dom, Finset.card_map, FinPerm.mem_map, FinPerm.inv_apply_self]
    exact h

def ends (n : ℕ) : Heap ℕ := Heap.union (Heap.single 0 (.num n)) (Heap.single 1 (.num n))
def side (i : ℕ) : Heap ℕ := Heap.union (Heap.single i (.num i)) (Heap.single 2 (.num 0))

private theorem admitted (h : Heap ℕ) :
    h ∈ domain.sat input ↔ h.dom.card = 2 ∧ (0 ∈ h.dom ∨ 1 ∈ h.dom) := Iff.rfl

theorem three :
    Edge (domain.sat input) (ends 0) (side 0) ∧
    Edge (domain.sat input) (side 0) (side 1) ∧
    Edge (domain.sat input) (side 1) (ends 1) := by
  have e (n : ℕ) : ends n ∈ domain.sat input := by
    simp [admitted, ends]
  have a : side 0 ∈ domain.sat input := by simp [admitted, side]
  have b : side 1 ∈ domain.sat input := by simp [admitted, side]
  refine ⟨⟨e 0, a, ?_⟩, ⟨a, b, ?_⟩, ⟨b, e 1, ?_⟩⟩
  all_goals apply compatible_iff.mpr
  all_goals simp [side, ends, Heap.union_val, Heap.single_val]

theorem not_two : ¬ ∃ r, Edge (domain.sat input) (ends 0) r ∧ Edge (domain.sat input) r (ends 1) := by
  rintro ⟨r, a, b⟩
  have same (k : ℕ) (h : k ∈ r.dom) (l : k = 0 ∨ k = 1) :
      (ends 0).val k = (ends 1).val k := by
    have e (n : ℕ) : k ∈ (ends n).dom := by simpa [ends] using l
    exact (compatible_iff.mp a.2.2 k (e 0) h).trans (compatible_iff.mp b.2.2 k h (e 1))
  rcases a.2.1.2 with k | k
  · have h := same 0 k (.inl rfl)
    simp [ends, Heap.union_val, Heap.single_val] at h
  · have h := same 1 k (.inr rfl)
    simp [ends, Heap.union_val, Heap.single_val] at h

theorem minimal : basis domain = domain := uniform_basis 2 fun _ _ h => h.1

theorem need_three : (supp (𝔸 := ℕ) input).card = 2 ∧
    ReflTransGen (Edge ((basis domain).sat input)) (ends 0) (ends 1) ∧
      ¬ ∃ r, Edge ((basis domain).sat input) (ends 0) r ∧ Edge ((basis domain).sat input) r (ends 1) := by
  rw [minimal]
  obtain ⟨a, b, c⟩ := three
  refine ⟨?_, ((ReflTransGen.single a).tail b).tail c, not_two⟩
  change (supp (𝔸 := ℕ) ((), ((0 : ℕ), (1 : ℕ)))).card = 2
  simp [supp_prod, supp_name, supp_punit]

/-- Separate one endpoint from all other heaps in this equivariant domain. -/
def marked : Assn (model ℕ) [Pair] where
  sat δ := {Heap.union (Heap.single δ.2.1 (.num 1)) (Heap.single δ.2.2 (.num 1))}
  smul_mem π _ _ h := by
    obtain rfl := Set.mem_singleton_iff.mp h
    rw [Heap.smul_union, Heap.smul_single, Heap.smul_single]
    rfl

abbrev P := diff domain marked
noncomputable abbrev Q := domain.and marked

private theorem partition : P.or Q = domain := by
  apply Assn.ext
  intro δ
  ext w
  change (w ∈ domain.sat δ ∧ w ∉ marked.sat δ) ∨
    (w ∈ domain.sat δ ∧ w ∈ marked.sat δ) ↔ w ∈ domain.sat δ
  tauto

private theorem outside : ¬ supp (𝔸 := ℕ) input.2 ⊆ supp input.1 := by
  change ¬ supp (𝔸 := ℕ) ((0 : ℕ), (1 : ℕ)) ⊆ supp (𝔸 := ℕ) ()
  simp [supp_prod, supp_name, supp_punit]

private theorem remainder : (unknown P Q).sat input = domain.sat input := by
  change (diff (basis (P.or Q)) (known ℕ [] Pair)).sat input = _
  rw [partition, minimal]
  ext w
  exact ⟨And.left, fun h => ⟨h, outside⟩⟩

private theorem start : ends 0 ∈ P.sat input := by
  refine ⟨by simp [admitted, ends], ?_⟩
  intro h
  have k := congrArg (fun w : Heap ℕ => w.val 0) (Set.mem_singleton_iff.mp h)
  simp [input, ends, Heap.single_val, Heap.union_val] at k

/-- The two-edge test itself can miss a heap of the core with two input names. -/
theorem misses_core : ends 0 ∈ (core P Q).sat input ∧
    ends 0 ∉ (twoStep (unknown P Q) P).sat input := by
  have mix : ends 0 ∈ (mixed P Q).sat input := by
    obtain ⟨a, b, c⟩ := three
    have back {p q} : Edge (domain.sat input) p q → Edge (domain.sat input) q p := by
      rintro ⟨l, r, w, f, g, i, j⟩
      exact ⟨r, l, w, g, f, j, i⟩
    have hp : side 1 ∈ P.sat input := by
      refine ⟨c.1, fun h => ?_⟩
      have k := congrArg (fun w : Heap ℕ => w.val 0) (Set.mem_singleton_iff.mp h)
      simp [input, side, Heap.single_val, Heap.union_val] at k
    have hq : ends 1 ∉ P.sat input := fun h => h.2 rfl
    change ends 0 ∈ (unknown P Q).sat input ∧ ∃ p,
      ((p ∈ (unknown P Q).sat input ∧ p ∈ P.sat input) ∧
        ∃ q, (q ∈ (unknown P Q).sat input ∧ q ∉ P.sat input) ∧ Compatible p q) ∧
        ReflTransGen (Edge ((unknown P Q).sat input)) p (ends 0)
    rw [remainder]
    exact ⟨a.1, side 1, ⟨⟨c.1, hp⟩, ends 1, ⟨c.2.1, hq⟩, c.2.2⟩,
      (ReflTransGen.single (back b)).tail (back a)⟩
  constructor
  · have off : Disjoint (ends 0).dom (supp (𝔸 := ℕ) input.1) := by
      change Disjoint _ (supp (𝔸 := ℕ) ())
      rw [supp_punit]
      exact Finset.disjoint_empty_right _
    exact ⟨mix, _, EntryRetractions.ambiguous_of_disjoint off outside mix, .refl⟩
  · change ¬ Across ((unknown P Q).sat input) (P.sat input) (ends 0)
    rw [remainder]
    rintro ⟨r, q, i, j, diff⟩
    have mark : q ∈ marked.sat input := by
      by_contra no
      exact diff.mp start ⟨j.2.1, no⟩
    change q = ends 1 at mark
    subst q
    exact not_two ⟨r, i, j⟩
end Two

end SSA.RootedMeet.Limits
