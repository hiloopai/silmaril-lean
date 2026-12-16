module

public import Silmaril.SSA.WitnessPackets.Names.Defs
import Silmaril.SSA.BasePreservation.Endpoints.Thms
import Silmaril.Proofs.SSA.WitnessPackets.Basis
import Silmaril.Proofs.SSA.WitnessPackets.Names

/-! Bound what any available determinate packet, even of a different key sort, can accomplish. -/

public section

namespace SSA.WitnessPackets.Proofs

open Ref Nom SSA.Std RecordBasis RecordSaturation SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y Z : sig.Ty}
  {P : Assn (model N) (A :: Y :: Γ)} {γ : (model N).env Γ} {x : (model N).ty A}
  {z : (model N).ty Z} {p w : Heap N} {q : Packet N Γ A Z}

-- If the receiver knows none of the cell addresses, move every cell
-- and every unknown argument name. Both copies can coexist.
private theorem reached (hp : p ∈ q.store.sat ((γ, z), x)) (hd : Disjoint p.dom (supp (γ, z))) :
    supp (𝔸 := N) x ⊆ supp (γ, z) := by
  let F := supp (𝔸 := N) (γ, z)
  let S := p.dom ∪ (supp x \ F)
  have dis : Disjoint S F := Finset.disjoint_union_left.mpr
    ⟨hd, Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2⟩
  obtain ⟨π, fix, apart⟩ := exists_fresh_perm S F (p.dom ∪ supp x) dis
  have moved {a : N} (ha : a ∈ S) : π a ∉ p.dom ∪ supp x :=
    Finset.disjoint_left.mp apart (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
  have dj : Disjoint (π • p).dom p.dom := by
    rw [Heap.smul_dom]
    refine Finset.disjoint_left.mpr fun k hk a => ?_
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hk
    exact moved (Finset.mem_union_left _ hl) (Finset.mem_union_left _ a)
  have j : Join (π • p) p (Heap.union (π • p) p) := ⟨dj, rfl⟩
  have h := q.store.smul_mem π ((γ, z), x) p hp
  change π • p ∈ q.store.sat (π • (γ, z), π • x) at h
  rw [smul_eq_of_fixes_supp fix] at h
  have e : x = π • x := (q.determinate (γ, z) j (join_comm j) hp h).1
  intro k hk
  by_contra ne
  have v : π k ∈ supp (𝔸 := N) x := by rw [e, mem_supp_smul]; simpa using hk
  exact moved (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk, ne⟩)) (Finset.mem_union_right _ v)

private theorem transfer (c : q.Covers P) (hw : w ∈ (basis (hidden P)).sat (γ, x))
    (hp : p ∈ q.store.sat ((γ, z), x)) {π : FinPerm N} (fix : ∀ a ∈ supp (γ, x), π a = a)
    (dj : Disjoint (π • p).dom w.dom) :
    ∃ y, supp (𝔸 := N) (π • z) ⊆ supp (γ, y) ∧ w ∈ P.sat ((γ, y), x) := by
  have e : (π • γ, π • x) = (γ, x) := smul_eq_of_fixes_supp (x := (γ, x)) fix
  have h := q.store.smul_mem π ((γ, z), x) p hp
  change π • p ∈ q.store.sat ((π • γ, π • z), π • x) at h
  rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2] at h
  obtain ⟨y, hy, wy⟩ := c γ x w hw.1 (π • z) (π • p) (Heap.union (π • p) w) h ⟨dj, rfl⟩
  exact ⟨y, hy, at_basis hw wy⟩

-- Move a chosen key component to the requested name k, avoiding the
-- domain but allowing pointers in w to target k. The input heap stays put.
private theorem place_name {a k : N} (F : Finset N) (ha : a ∉ F) (hk : k ∉ F ∪ w.dom)
    (hd : Disjoint p.dom F) :
    ∃ π : FinPerm N, (∀ b ∈ F, π b = b) ∧ π a = k ∧ Disjoint (π • p).dom w.dom := by
  obtain ⟨ρ, fix, away⟩ := exists_fresh_perm (p.dom ∪ {a}) F w.dom
    (Finset.disjoint_union_left.mpr ⟨hd, Finset.disjoint_singleton_left.mpr ha⟩)
  have outside : ρ a ∉ F ∪ w.dom := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact ha (ρ.injective (fix _ h) ▸ h)
    · exact Finset.disjoint_left.mp away (Finset.mem_map.mpr
        ⟨a, Finset.mem_union_right _ (Finset.mem_singleton_self a), rfl⟩) h
  let σ := FinPerm.swap (ρ a) k
  have stable {b : N} (hb : b ∈ F ∪ w.dom) : σ b = b :=
    FinPerm.swap_apply_of_ne_of_ne (fun e => outside (e ▸ hb)) (fun e => hk (e ▸ hb))
  refine ⟨σ * ρ, fun b h => ?_, FinPerm.swap_apply_left _ _, ?_⟩
  · change σ (ρ b) = b
    rw [fix b h, stable (Finset.mem_union_left _ h)]
  · rw [Heap.smul_dom]
    refine Finset.disjoint_left.mpr fun b hb v => ?_
    obtain ⟨i, hi, eq⟩ := Finset.mem_map.mp hb
    have g : ρ i = b := σ.injective (eq.trans (stable (Finset.mem_union_right _ v)).symm)
    exact Finset.disjoint_left.mp away (Finset.mem_map.mpr ⟨i, Finset.mem_union_left _ hi, g⟩) v

theorem packet_bound (c : q.Covers P) (γ : (model N).env Γ) (x : (model N).ty A) :
    let B := (basis (hidden P)).sat (γ, x)
    B ⊆ (hidden (visible P)).sat (γ, x) ∨
      ∀ w ∈ B, ∀ k ∉ supp (γ, x) ∪ w.dom, ∃ y, k ∈ supp (𝔸 := N) y ∧ w ∈ P.sat ((γ, y), x) := by
  let F := supp (𝔸 := N) (γ, x)
  have known : supp γ ⊆ F := by
    rw [show F = supp γ ∪ supp x from supp_prod _ _]
    exact Finset.subset_union_left
  obtain ⟨z, p, hp, hd⟩ := unoccupied q γ x F
  by_cases hz : supp (𝔸 := N) z ⊆ F
  · left
    have s : supp (𝔸 := N) (γ, z) ⊆ F := by
      rw [supp_prod]
      exact Finset.union_subset known hz
    have hx := reached hp (hd.mono_right s)
    intro w hw
    obtain ⟨π, fix, away⟩ := exists_fresh_perm p.dom F w.dom hd
    obtain ⟨y, hy, wy⟩ := transfer c hw hp fix away
    have e : π • z = z := smul_eq_of_fixes_supp fun k hk => fix k (hz hk)
    rw [e] at hy
    refine ⟨y, wy, hx.trans ?_⟩
    rw [supp_prod]
    exact Finset.union_subset (by rw [supp_prod]; exact Finset.subset_union_left) hy
  · right
    obtain ⟨a, az, af⟩ := Finset.not_subset.mp hz
    intro w hw k hk
    obtain ⟨π, fix, e, away⟩ := place_name F af hk hd
    obtain ⟨y, hy, wy⟩ := transfer c hw hp fix away
    have m : k ∈ supp (𝔸 := N) (π • z) := by rw [← map_supp]; exact Finset.mem_map.mpr ⟨a, az, e⟩
    rw [supp_prod] at hy
    refine ⟨y, (Finset.mem_union.mp (hy m)).resolve_left ?_, wy⟩
    rw [supp_prod] at hk
    exact fun h => hk (Finset.mem_union_left _ (Finset.mem_union_left _ h))

theorem inputCover_of_one (c : q.Covers P)
    (n : ∀ γ x, ((hidden P).sat (γ, x)).Nonempty → missing γ x ≤ 1) : InputCover P := by
  intro γ x
  rcases packet_bound c γ x with h | h
  · exact .inl h
  right
  intro w hw K size fresh
  have bound := n γ x ⟨w, hw.1⟩
  rcases (show K.card = 0 ∨ K.card = 1 by omega) with e | e
  · obtain ⟨y, hy⟩ := hw.1
    exact ⟨y, by rw [Finset.card_eq_zero.mp e]; exact Finset.empty_subset _, hy⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp e
    obtain ⟨y, ay, py⟩ := h w hw a (Finset.disjoint_singleton_left.mp fresh)
    exact ⟨y, Finset.singleton_subset_iff.mpr ay, py⟩

local notation "D" => Der (specs N) (HeapTypicality.effects N)

theorem base_obstruction (h : ∃ Γ Y, ExFailure N Γ Y) :
    ∃ (Γ : Ctx sig) (b : SBase) (C A : sig.Ty)
      (t u : RTm (model N) Γ (.arr C) (.lab (.arr A))) (P : Assn (model N) (A :: .base b :: Γ)),
      let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
      let B := LTyR.arr A P .none
      Upward B ∧ D (.eqLab L.wk t.wk u.wk B) ∧ ¬ D (.eqLab L t u B.ex) ∧ ¬ InputCover P := by
  obtain ⟨Γ, b, C, A, t, u, P, up, d, bad⟩ := base_failure_iff.mp h
  obtain ⟨dt, du⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  refine ⟨Γ, b, C, A, t, u, P, up, d, bad, fun ok => ?_⟩
  obtain ⟨_, c⟩ := packet_of_basis ok
  exact bad (ex_arrow c ⟨dt, du, d⟩).equation

end SSA.WitnessPackets.Proofs
