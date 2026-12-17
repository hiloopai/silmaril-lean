module

public import Silmaril.SSA.HavocResponse.Free.Defs
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-! # The two shared keys determine which footprint can be removed -/

@[expose] public section

namespace SSA.HavocResponse.Free.Proofs

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {x y l : 𝔸}
local notation "I" => model 𝔸
local notation "Q" => footprint 𝔸

noncomputable def args (x y l : 𝔸) : (I).env ctx := ((((), x), y), l)

def triple (x y l : 𝔸) : Heap 𝔸 :=
  (twoCells x y (.num 0) (.num 0)).union (Heap.single l (.num 0))

private theorem members {p : Heap 𝔸} :
    p ∈ (Q).sat (args x y l) ↔ x ≠ y ∧
      ((∃ v w, p = twoCells x y v w ∧ (v = .num 1 ∨ w = .num 1)) ∨
        (l ≠ x ∧ l ≠ y ∧ p = triple x y l)) := by
  simp only [footprint, address, Assn.or, Assn.star, pt, ptAny, val_var_s, Std.val_var_z, val_numT,
    args, Set.mem_union, SepAlg.star, Set.mem_ofPred_eq, Heap.join_iff]
  simp [twoCells, triple]
  simp [and_or_left, exists_or, and_assoc, or_assoc]

omit [Infinite 𝔸] in
private theorem pair_values (ne : x ≠ y) (v w : Val 𝔸) :
    (twoCells x y v w).val x = some v ∧ (twoCells x y v w).val y = some w := by
  simp [twoCells, Heap.union_val, Heap.single_val, ne.symm]

omit [Infinite 𝔸] in
private theorem triple_zeroed (x y l : 𝔸) : Zeroed (triple x y l) := by
  intro a v h
  simp only [triple, twoCells, Heap.union_val, Heap.single_val] at h
  split_ifs at h <;> simp_all

-- In any common extension the two key values determine the entire part.
private theorem recover {p g h : Heap 𝔸} (hp : p ∈ (Q).sat (args x y l)) (j : Join p g h) :
    ∃ v w, h.val x = some v ∧ h.val y = some w ∧
      p = if v = .num 0 ∧ w = .num 0 then triple x y l else twoCells x y v w := by
  obtain ⟨ne, h | h⟩ := members.mp hp
  · obtain ⟨v, w, rfl, tag⟩ := h
    obtain ⟨a, b⟩ := pair_values ne v w
    refine ⟨v, w, Heap.join_val j a, Heap.join_val j b, ?_⟩
    rcases tag with rfl | rfl <;> simp
  · obtain ⟨_, _, rfl⟩ := h
    obtain ⟨a, b⟩ := pair_values ne (.num 0) (.num 0)
    exact ⟨_, _, Heap.join_val j (Heap.union_val_left a _),
      Heap.join_val j (Heap.union_val_left b _), by simp⟩

theorem precise (γ : (I).env ctx) : (((Q).wk (A := .unit)).fam γ).Determinate := by
  obtain ⟨⟨⟨_, x⟩, y⟩, l⟩ := γ
  intro h g p g' p' u u' j j' a b
  obtain ⟨v, w, av, aw, ap⟩ := recover (x := x) (y := y) (l := l) a (join_comm j)
  obtain ⟨v', w', bv, bw, bp⟩ := recover (x := x) (y := y) (l := l) b (join_comm j')
  rw [Option.some.inj (bv.symm.trans av), Option.some.inj (bw.symm.trans aw), ← ap] at bp
  rw [bp] at j'
  exact ⟨rfl, join_cancel j j'⟩

theorem bound (γ : (I).env ctx) {p : Heap 𝔸} (hp : p ∈ (Q).sat γ) : p.dom.card ≤ 3 := by
  obtain ⟨⟨⟨_, x⟩, y⟩, l⟩ := γ
  obtain ⟨ne, ⟨_, _, rfl, _⟩ | ⟨nx, ny, rfl⟩⟩ := (members (x := x) (y := y) (l := l)).mp hp
  · simp [twoCells, ne]
  · simp [triple, twoCells, ne, nx.symm, ny.symm]

theorem row_mem (ne : x ≠ y) (l : 𝔸) (v : Val 𝔸) : twoCells x y (.num 1) v ∈ (Q).sat (args x y l) :=
  members.mpr ⟨ne, .inl ⟨_, _, rfl, .inl rfl⟩⟩

theorem selected_eq (ne : x ≠ y) (nx : l ≠ x) (ny : l ≠ y) :
    (selected Q).sat (args x y l) = {triple x y l} := by
  have mem : triple x y l ∈ (Q).sat (args x y l) := members.mpr ⟨ne, .inr ⟨nx, ny, rfl⟩⟩
  have zeros := triple_zeroed x y l
  have hs : Selectable ((Q).sat (args x y l)) := by
    refine ⟨⟨_, mem, zeros⟩, x, y, ⟨ne, fun v => ⟨row_mem ne l v, ?_⟩⟩, ?_⟩
    · refine members.mpr ⟨ne, .inl ⟨v, .num 1, ?_, .inr rfl⟩⟩
      exact Heap.union_comm (by simp [ne.symm])
    · intro p hp
      obtain ⟨_, ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩⟩ := members.mp hp <;> simp [twoCells, triple]
  ext p
  refine ⟨fun hp => ?_, fun e => ?_⟩
  · exact unique_zeroed (precise (args x y l)) hp.1 mem (hp.2 hs) zeros
  · obtain rfl := Set.mem_singleton_iff.mp e
    exact ⟨mem, fun _ => zeros⟩

end SSA.HavocResponse.Free.Proofs
