module

public import Silmaril.Dwarf.Info.Traversal.Defs
import Silmaril.Dwarf.Tables.Thms

public section
namespace Silmaril.Proofs.Dwarf.Info.Traversal

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Traversal
open Tables (Tiling Extent)

variable {p : Profile} {h : Header} {i j k : Nat} {xs ys : List Extent}

theorem first_gt (h : Header) : h.id.start + h.format.lengthSize < h.first := by
  by_cases hv : h.version = .v4 <;> simp only [Header.first, beq_iff_eq, hv, ↓reduceIte] <;> omega

private theorem append (a : Tiling i j xs) (b : Tiling j k ys) : Tiling i k (xs ++ ys) := by
  induction a with
  | empty => exact b
  | next lt _ ih => exact .next lt (ih b)

private theorem forest {stack : List Nat} {evs : List Event} (wf : Forest p h i stack evs) :
    Tiling i h.stop ((evs.map (.event h.id)).map Record.extent) := by
  induction wf with
  | done => exact .empty _
  | close lt _ ih => exact .next lt ih
  | entry fits _ _ ih =>
    rw [← fits.1]
    exact .next fits.2.1 ih

private theorem unit {u : DebugUnit} (wf : u.WellFormed p) :
    Tiling u.header.id.start u.header.stop ((records u).map Record.extent) := by
  have lt := first_gt u.header
  refine .next (by omega) ?_
  rw [← wf.2.1.1]
  exact .next wf.2.1.2.1 (forest wf.2.2)

theorem info_tiling {obj : Nat} {s : Space} {us : List DebugUnit} (cov : Covers p obj s j i us) :
    Tiling i j ((us.flatMap records).map Record.extent) := by
  induction us generalizing i with
  | nil => cases cov; exact .empty _
  | cons u us ih =>
    simp only [List.flatMap_cons, List.map_append]
    have hd := unit cov.2.1
    rw [cov.1] at hd
    exact append hd (ih cov.2.2)

theorem unit_tiling {obj : Nat} {s : Space} {us : List DebugUnit} (cov : Covers p obj s j i us) :
    Tiling i j (us.map (fun u => ⟨u.header.id.start, u.header.stop⟩)) := by
  induction us generalizing i with
  | nil => cases cov; exact .empty _
  | cons u us ih =>
    have lt := first_gt u.header
    obtain ⟨pos, lo, hi, _⟩ := cov.2.1.2.1
    have start := congrArg UnitId.start cov.1
    simp only [List.map_cons, cov.1]
    exact .next (by dsimp at start; omega) (ih cov.2.2)

private theorem lower (a : Tiling i j xs) {x : Extent} (hx : x ∈ xs) : i ≤ x.start := by
  induction a with
  | empty => contradiction
  | next lt _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_of_lt lt) (ih hx)

theorem starts_distinct {α : Type} {f : α → Extent} {rs : List α}
    (a : Tiling i j (rs.map f)) : (rs.map (fun r => (f r).start)).Nodup := by
  have aux {i j xs} (h : Tiling i j xs) : (xs.map Extent.start).Nodup := by
    induction h with
    | empty => simp
    | next lt tail ih =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro mem
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
      have := lower tail hx
      dsimp at eq
      omega
  simpa [Function.comp_def] using aux a

theorem find_start {α : Type} {key : α → Nat} {rs : List α} {x : α}
    (nd : (rs.map key).Nodup) (mem : x ∈ rs) : rs.find? (fun r => key r == key x) = some x := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
      have ne : key a ≠ key x := fun eq => fresh (List.mem_map.mpr ⟨x, mem, eq.symm⟩)
      simpa [ne] using ih nd mem

theorem atStart_iff {e : Wire.Endian} {sections : Sections} {obj : Nat} {s : Space}
    {idx : Index} (h : Complete p e sections obj s idx) {r : Record} :
    idx.atStart i = some r ↔ r ∈ idx.records ∧ r.extent.start = i := by
  constructor
  · intro found
    have eq := List.find?_some found
    exact ⟨List.mem_of_find?_eq_some found, eq_of_beq eq⟩
  · rintro ⟨mem, rfl⟩
    obtain ⟨_, _, _, _, _, cov, _⟩ := h
    exact find_start (starts_distinct (info_tiling cov)) mem

end Silmaril.Proofs.Dwarf.Info.Traversal
