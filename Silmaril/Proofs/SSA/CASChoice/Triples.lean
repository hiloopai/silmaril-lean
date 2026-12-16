module

public import Silmaril.SSA.CASChoice.Triples.Defs

public section
namespace SSA.CASChoice.Proofs

open Nom RAV SepAlg
variable {A : Type} [DecidableEq A] [Infinite A]
    {V U W : RA.View A} {m n k : Mem A} {B C : Finset A} {b d : Bit}
    {P : Set (RA.View A × Mem A)} {Q : Set (Bit × RA.View A × Mem A)}

-- In every representative the original view and memory are fixed.
-- The single new timestamp moves with its bound name.
theorem representative (h : RPoolExitsV (machine A) (casPool A, Views.init V) m B b U n)
    (eq : Res.mk B (b, U, n) = Res.mk C (d, W, k)) :
    d = b ∧ k = m ∧ V ≤ W ∧ ∃ l ∈ C, V.ts l = 0 ∧ 0 < W.ts l ∧ W = V.set l (W.ts l) := by
  obtain ⟨rfl, mem, le, view, l, inB, t, pos, set⟩ := cas_clean h
  obtain ⟨π, image, names⟩ := Res.mk_eq_mk.1 eq
  change π • (b, U, n) = (d, W, k) at image
  change ∀ a ∈ supp (𝔸 := A) (b, U, n), (a ∉ B → π a = a) ∧ (a ∈ B ↔ π a ∈ C) at names
  rw [supp_prod, supp_prod] at names
  have hv : π • V = V := supp_supports V π fun a ha =>
    (names a (Finset.mem_union_right _ (Finset.mem_union_left _ (RA.View.supp_subset_of_le le ha)))).1
      (Finset.disjoint_right.1 view ha)
  have hm : π • n = n := supp_supports n π fun a ha =>
    (names a (Finset.mem_union_right _ (Finset.mem_union_right _ ha))).1
      (Finset.disjoint_right.1 mem ha)
  have hb : π • b = b := by cases b <;> rfl
  rw [Prod.smul_mk, Prod.smul_mk, hb, hm, Prod.mk.injEq, Prod.mk.injEq] at image
  obtain ⟨rfl, rfl, rfl⟩ := image
  have inU : l ∈ supp (𝔸 := A) U := RA.View.mem_supp.2 (by rw [set, RA.View.set_ts_self]; omega)
  have inC := (names l (Finset.mem_union_right _ (Finset.mem_union_left _ inU))).2.1 inB
  have mono := RA.View.smul_le (π := π) le
  rw [hv] at mono
  refine ⟨rfl, rfl, mono, π l, inC, ?_, ?_⟩
  · rw [← hv, RA.View.smul_ts]
    simpa using RA.View.ts_eq_zero (Finset.disjoint_left.1 view inB)
  · rw [set, RA.View.smul_set, hv, RA.View.set_ts_self]
    exact ⟨pos, rfl⟩

private theorem public_rep {X : Type} [Nominal A X] {x y : X} (eq : Res.mk ∅ x = Res.mk C y) :
    x = y := by
  obtain ⟨π, rfl', names⟩ := Res.mk_eq_mk.1 eq
  exact (supp_supports x π fun a ha => (names a ha).1 (by simp)).symm.trans rfl'

private theorem no_stalling (σ : Pool A Bit) (ht : ∀ V m, Total σ V m)
    (h : RPoolTripleV (machine A) σ P Q) : RPoolTripleTotalV (machine A) σ P Q :=
  ⟨h, fun V _ _ m _ _ => ⟨(ht V m).2.2, (ht V m).2.1⟩⟩

theorem flip_triple_iff :
    RPoolTripleTotalV (machine A) (flipPool A) P Q ↔ ∀ V p, (V, p) ∈ P → ∀ b, (b, V, p) ∈ Q := by
  constructor
  · intro h V p hp b
    have run := (flip_run (b := b) (V := V) (m := p)).2 ⟨rfl, rfl, rfl⟩
    obtain ⟨_, _, _, p', _, eq, _, join, _, post⟩ := (h.1 V p emp p hp (join_emp p)).2 _ _ _ _ run ∅
    have same := public_rep eq
    rw [join_func join (join_emp p')] at same
    rwa [same]
  · intro post
    apply no_stalling _ (fun V m => (both_total V m).2)
    intro V p g m hp hj
    refine ⟨(both_total V m).2.1, ?_⟩
    intro B b U n run F
    obtain ⟨rfl, rfl, rfl⟩ := flip_run.1 run
    exact ⟨∅, b, U, p, n, rfl, Finset.disjoint_empty_left _, hj, le_rfl, post _ _ hp _⟩

-- For sufficiency we are free to rename the new timestamp away from
-- a finite set that may depend on the desired postcondition.
private theorem cas_triple
    (post : ∀ V p, (V, p) ∈ P → ∀ b, ∃ D : Finset A,
      ∀ W, V ≤ W → (∃ l ∉ D, V.ts l = 0 ∧ 0 < W.ts l ∧ W = V.set l (W.ts l)) → (b, W, p) ∈ Q) :
    RPoolTripleTotalV (machine A) (casPool A) P Q := by
  apply no_stalling _ (fun V m => (both_total V m).1)
  intro V p g m hp hj
  refine ⟨(both_total V m).1.1, ?_⟩
  intro B b U n run F
  obtain ⟨D, holds⟩ := post V p hp b
  obtain ⟨C, ⟨d, W, k⟩, eq, fresh⟩ := Res.exists_rep_disjoint (Res.mk B (b, U, n)) (F ∪ D)
  obtain ⟨same, kept, le, l, inC, rest⟩ := representative run eq
  subst d
  subst k
  obtain ⟨ok, avoids⟩ := Finset.disjoint_union_right.1 fresh
  exact ⟨C, b, W, p, m, eq, ok, hj, le, holds W le ⟨l, Finset.disjoint_left.1 avoids inC, rest⟩⟩

theorem upward (mono : ∀ b V W p, V ≤ W → (b, V, p) ∈ Q → (b, W, p) ∈ Q)
    (h : RPoolTripleTotalV (machine A) (flipPool A) P Q) :
    RPoolTripleTotalV (machine A) (casPool A) P Q :=
  cas_triple fun V p hp b => ⟨∅, fun W le _ => mono b V W p le (flip_triple_iff.1 h V p hp b)⟩

theorem triples_iff (hq : FiniteView Q) :
    RPoolTripleTotalV (machine A) (casPool A) P Q ↔ RPoolTripleTotalV (machine A) (flipPool A) P Q := by
  rw [flip_triple_iff]
  constructor
  · intro h V p hp b
    obtain ⟨D, holds⟩ := hq b V p
    obtain ⟨B, U, run⟩ := cas_possible V p b
    obtain ⟨C, d, W, p', _, eq, fresh, join, _, post⟩ := (h.1 V p emp p hp (join_emp p)).2 _ _ _ _ run D
    obtain ⟨same, kept, _, l, inC, _, _, set⟩ := representative run eq
    have mem := (join_func (join_emp p') join).trans kept
    rw [same, mem] at post
    apply (holds W ?_).1 post
    intro a ha
    have ne : a ≠ l := fun e => Finset.disjoint_left.1 fresh inC (e ▸ ha)
    rw [set, RA.View.set_ts_ne _ _ ne]
  · intro post
    apply cas_triple
    intro V p hp b
    obtain ⟨D, holds⟩ := hq b V p
    refine ⟨D, ?_⟩
    rintro W _ ⟨l, out, _, _, set⟩
    apply (holds W ?_).2 (post V p hp b)
    intro a ha
    have ne : a ≠ l := fun e => out (e ▸ ha)
    rw [set, RA.View.set_ts_ne _ _ ne]

theorem separates :
    let Q : Set (Bit × RA.View A × Mem A) := {z | ∃ l, 0 < z.2.1.ts l}
    RPoolTripleTotalV (machine A) (casPool A) Set.univ Q ∧
      ¬ RPoolTripleTotalV (machine A) (flipPool A) Set.univ Q := by
  refine ⟨cas_triple (fun _ _ _ _ => ⟨∅, fun _ _ ⟨l, _, _, pos, _⟩ => ⟨l, pos⟩⟩), ?_⟩
  intro h
  obtain ⟨_, pos⟩ := flip_triple_iff.1 h RA.View.zero emp (Set.mem_univ _) (.inl .unit)
  exact Nat.lt_irrefl 0 pos

end SSA.CASChoice.Proofs
