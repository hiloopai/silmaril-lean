module

public import Silmaril.Machine.Memory.Thms
public import Mathlib.Data.Set.Subsingleton

namespace Silmaril.Machine.Memory

open Silmaril Silmaril.Cellwise

noncomputable section

@[simp] theorem normalizeCell_subset (s : Set UInt8) : s ⊆ normalizeCell s := by
  classical
  by_cases h : s.Subsingleton
  · simp [normalizeCell, h]
  · simp [normalizeCell, h]

theorem normalizeCell_cellOK (s : Set UInt8) : CellOK (normalizeCell s) := by
  classical
  by_cases h : s.Subsingleton
  · exact Or.inl (by simp [normalizeCell, h])
  · exact Or.inr (by simp [normalizeCell, h])

theorem normalizeCell_subset_iff {s t : Set UInt8} (ht : CellOK t) :
    normalizeCell s ⊆ t ↔ s ⊆ t := by
  constructor
  · intro h
    exact fun x hx => h (normalizeCell_subset s hx)
  · intro h
    classical
    by_cases hs : s.Subsingleton
    · simpa [normalizeCell, hs] using h
    · rcases ht with ht | ht
      · have hs' : s.Subsingleton := by
          intro a ha b hb
          exact ht (h ha) (h hb)
        exact False.elim (hs hs')
      · simp [normalizeCell, hs, ht]

theorem normalizeCell_eq_of_cellOK {s : Set UInt8} (h : CellOK s) :
    normalizeCell s = s := by
  apply Set.ext
  intro x
  constructor
  · exact fun hx => (normalizeCell_subset_iff h).mpr (fun _ hy => hy) hx
  · exact fun hx => normalizeCell_subset s hx

theorem normalizeCell_nonempty_iff (s : Set UInt8) :
    (normalizeCell s).Nonempty ↔ s.Nonempty := by
  constructor
  · intro h
    by_contra hn
    have he : s = ∅ := by
      apply Set.ext
      intro x
      constructor
      · intro hx
        exact False.elim (hn ⟨x, hx⟩)
      · intro hx
        simp at hx
    have hc : normalizeCell s = ∅ := by
      rw [he]
      simp [normalizeCell]
    rw [hc] at h
    rcases h with ⟨x, hx⟩
    simp at hx
  · intro h
    rcases h with ⟨x, hx⟩
    exact ⟨x, normalizeCell_subset s hx⟩

public def le (n m : Nondet) : Prop :=
  ∀ s v, n.toExtension.Agrees s v → m.toExtension.Agrees s v

infix:50 " ≼ " => le

theorem Nondet.le_iff_point_subset {n m : Nondet} :
    n ≼ m ↔ ∀ a, n.point a ⊆ m.point a := by
  constructor
  · intro h a b hb
    obtain ⟨v, hv, hget⟩ := (PackedSlice.mem_iff_read_one n.point a b).mp hb
    exact (PackedSlice.mem_iff_read_one m.point a b).mpr
      ⟨v, (m.coherent _ _).mp (h ⟨a, 1⟩ v ((n.coherent _ _).mpr hv)), hget⟩
  · intro h s v hv
    apply (m.coherent _ _).mpr
    rw [PackedSlice.agrees_iff]
    intro i hi
    have hv' := (n.coherent _ _).mp hv
    rw [PackedSlice.agrees_iff] at hv'
    exact h _ (hv' i hi)

theorem Nondet.le_toUninit (n : Nondet) : n ≼ n.toUninit.freeze := by
  rw [Nondet.le_iff_point_subset]
  intro a
  exact normalizeCell_subset (n.point a)

theorem Nondet.toUninit_le_iff {n : Nondet} {u : Uninit} :
    n.toUninit.freeze ≼ u.freeze ↔ n ≼ u.freeze := by
  rw [Nondet.le_iff_point_subset, Nondet.le_iff_point_subset]
  constructor
  · intro h a
    exact (normalizeCell_subset (n.point a)).trans (h a)
  · intro h a
    exact (normalizeCell_subset_iff (u.fiber_kind a)).mpr (h a)

theorem Nondet.toUninit_least {n : Nondet} {u : Uninit} (h : n ≼ u.freeze) :
    n.toUninit.freeze ≼ u.freeze := Nondet.toUninit_le_iff.mpr h

theorem Nondet.ext {a b : Nondet} (h : a.point = b.point) : a = b := by
  cases a with
  | mk ea pa ha =>
    cases b with
    | mk eb pb hb =>
      cases h
      have he : ea = eb := by
        cases ea with
        | mk ra =>
          cases eb with
          | mk rb =>
            congr
            funext s v
            exact propext (ha s v |>.trans (hb s v).symm)
      cases he
      rfl

public theorem Uninit.toUninit_freeze (u : Uninit) :
    u.freeze.toUninit = u := by
  apply Uninit.ext
  apply Nondet.ext
  funext a
  exact normalizeCell_eq_of_cellOK (u.fiber_kind a)

@[simp] theorem Nondet.toUninit_idempotent (n : Nondet) :
    n.toUninit.freeze.toUninit = n.toUninit := by
  apply Uninit.ext
  apply Nondet.ext
  funext a
  exact normalizeCell_eq_of_cellOK (n.toUninit.fiber_kind a)

public theorem Nondet.toUninit_support (n : Nondet) :
    support n.toUninit.point = support n.point := by
  ext a
  exact normalizeCell_nonempty_iff (n.point a)

def strictOverapprox : Nondet :=
  { toExtension := ⟨fun s v => PackedSlice.Agrees (fun _ => ({0, 1} : Set UInt8)) s v⟩
    point := fun _ => ({0, 1} : Set UInt8)
    coherent := fun _ _ => Iff.rfl }

theorem strictOverapprox_not_uninit :
    ¬ ∃ u : Uninit, u.point 0 = strictOverapprox.point 0 := by
  rintro ⟨u, h⟩
  have h' : u.point 0 = ({0, 1} : Set UInt8) := by simpa [strictOverapprox] using h
  rcases u.fiber_kind 0 with hu | hu
  · have h0 : (0 : UInt8) ∈ u.point 0 := by rw [h']; simp
    have h1 : (1 : UInt8) ∈ u.point 0 := by rw [h']; simp
    have e : (0 : UInt8) = 1 := hu h0 h1
    exact (by decide : (0 : UInt8) ≠ 1) e
  · have h2 : (2 : UInt8) ∈ u.point 0 := by rw [hu]; exact Set.mem_univ 2
    rw [h'] at h2
    simp at h2

theorem strictOverapprox_le_toUninit :
    strictOverapprox ≼ strictOverapprox.toUninit.freeze :=
  Nondet.le_toUninit strictOverapprox

theorem strictOverapprox_not_reverse :
    ¬ strictOverapprox.toUninit.freeze ≼ strictOverapprox := by
  rw [Nondet.le_iff_point_subset]
  intro h
  have h2 : (2 : UInt8) ∈ strictOverapprox.toUninit.point 0 := by
    rw [Memory.Nondet.toUninit_point]
    have hn : ¬ (({0, 1} : Set UInt8).Subsingleton) := by
      intro hs
      exact (by decide : (0 : UInt8) ≠ 1) (hs (by simp) (by simp))
    simp [strictOverapprox, normalizeCell, hn]
  have h3 := h 0 h2
  simp [strictOverapprox] at h3

end
end Silmaril.Machine.Memory
