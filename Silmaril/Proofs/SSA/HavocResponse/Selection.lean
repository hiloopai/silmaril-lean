module

public import Silmaril.SSA.HavocResponse.Policy.Defs

/-! # Precision forces the same zeroed heap in larger predicates -/

public section

namespace SSA.HavocResponse.Proofs

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] {S : Set (Heap 𝔸)}

theorem smul_two (π : FinPerm 𝔸) (x y : 𝔸) (v w : Val 𝔸) :
    π • twoCells x y v w = twoCells (π x) (π y) (π • v) (π • w) := by
  simp only [twoCells, Heap.smul_union, Heap.smul_single]

omit [DecidableEq 𝔸] in
theorem zeroed_smul (π : FinPerm 𝔸) {p : Heap 𝔸} (hp : Zeroed p) : Zeroed (π • p) := by
  intro x v e
  rw [Heap.smul_val] at e
  cases hx : p.val (π⁻¹ x) with
  | none => simp [hx] at e
  | some w =>
    rw [hx, hp _ _ hx] at e
    exact (Option.some.inj e).symm

theorem selectable_smul (π : FinPerm 𝔸) (hs : Selectable S) : Selectable (π • S) := by
  obtain ⟨⟨p, hp, zp⟩, x, y, ⟨ne, row⟩, dom⟩ := hs
  refine ⟨⟨π • p, Set.smul_mem_smul_set hp, zeroed_smul π zp⟩,
    π x, π y, ⟨?_, ?_⟩, ?_⟩
  · exact fun e => ne (π.toEmbedding.injective e)
  · intro v
    obtain ⟨a, b⟩ := row (π⁻¹ • v)
    have r := Set.smul_mem_smul_set (a := π) a
    have c := Set.smul_mem_smul_set (a := π) b
    simpa only [smul_two, Val.smul_num, smul_inv_smul] using And.intro r c
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hx, hy⟩ := dom q hq
    exact ⟨Finset.mem_map.mpr ⟨x, hx, rfl⟩, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩

theorem select_smul_mem (π : FinPerm 𝔸) {p : Heap 𝔸} (hp : p ∈ select S) :
    π • p ∈ select (π • S) := by
  refine ⟨Set.smul_mem_smul_set hp.1, fun hs => zeroed_smul π (hp.2 ?_)⟩
  simpa only [inv_smul_smul] using selectable_smul π⁻¹ hs

private def outside (q p : Heap 𝔸) : Heap 𝔸 where
  dom := q.dom \ p.dom
  val x := if x ∈ p.dom then none else q.val x
  hdom x := by by_cases e : x ∈ p.dom <;> simp [e, q.hdom]

private theorem extension (p q : Heap 𝔸) : Join p (outside q p) (p.union q) := by
  refine Heap.join_iff.mpr ⟨Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx), ?_⟩
  apply Heap.ext_val
  funext x
  by_cases e : x ∈ p.dom
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((p.hdom x).mp e)
    simp [Heap.union, hv]
  · simp [Heap.union, outside, e]

variable {Q : Fam 𝔸 Unit (Heap 𝔸)} {p q : Heap 𝔸}

-- On a common extension, determinacy identifies the complements.
theorem eq_of_overlap (hd : Q.Determinate) (hp : p ∈ Q.sat ()) (hq : q ∈ Q.sat ())
    (val : ∀ x v w, p.val x = some v → q.val x = some w → v = w) : p = q := by
  have e : p.union q = q.union p := by
    apply Heap.ext_val
    funext x
    change (p.val x).or (q.val x) = (q.val x).or (p.val x)
    cases a : p.val x <;> cases b : q.val x <;> try rfl
    rw [val _ _ _ a b]
  have j := extension p q
  have k := extension q p
  rw [← e] at k
  rw [(hd (join_comm j) (join_comm k) hp hq).2] at j
  exact join_cancel j k

theorem unique_zeroed (hd : Q.Determinate) (hp : p ∈ Q.sat ()) (hq : q ∈ Q.sat ())
    (zp : Zeroed p) (zq : Zeroed q) : p = q :=
  eq_of_overlap hd hp hq (fun x v w a b => (zp x v a).trans (zq x w b).symm)

private theorem forces_key (hd : Q.Determinate) (hp : p ∈ Q.sat ()) {x y : 𝔸}
    (row : ∀ v, twoCells x y (.num 1) v ∈ Q.sat ()) : x ∈ p.dom := by
  by_contra absent
  let v := (p.val y).getD (.num 1)
  have e : p = twoCells x y (.num 1) v := by
    apply eq_of_overlap hd hp (row v)
    intro z u w hu hw
    have zx : z ≠ x := fun eq => absent (eq ▸ Heap.mem_dom_of_eq_some hu)
    by_cases zy : z = y
    · subst z
      simpa [twoCells, Heap.union, Heap.single_val, zx, v, hu] using hw
    · simp [twoCells, Heap.union, Heap.single_val, zx, zy] at hw
  rw [e] at absent
  exact absent (by simp [twoCells, Heap.union])

theorem selectable_mono (hs : Selectable S) (h : S ⊆ Q.sat ()) (hd : Q.Determinate) :
    Selectable (Q.sat ()) := by
  obtain ⟨⟨p, hp, zp⟩, x, y, ⟨ne, rows⟩, _⟩ := hs
  have r := fun v => h (rows v).1
  have c := fun v => h (rows v).2
  exact ⟨⟨p, h hp, zp⟩, x, y, ⟨ne, fun v => ⟨r v, c v⟩⟩,
    fun _ hk => ⟨forces_key hd hk r, forces_key hd hk c⟩⟩

end SSA.HavocResponse.Proofs
