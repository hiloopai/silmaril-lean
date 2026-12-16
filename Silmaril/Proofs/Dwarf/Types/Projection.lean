module

public import Silmaril.Dwarf.Types.Defs
import Silmaril.Proofs.Dwarf.Types.Correctness

public section
namespace Silmaril.Proofs.Dwarf.Types.Selection

open Silmaril.Dwarf.Types

variable {g : Graph} {key : Nat → Nat} {abi : ABI}

theorem bytes_rename (s : Shape) : (s.rename key).bytes = s.bytes := by
  cases s <;> rfl

theorem select_rename (s : Shape) (sel : Selector) :
    (s.rename key).select? sel = (s.select? sel).map (Span.rename key) := by
  cases s <;> cases sel <;> simp [Shape.rename, Shape.select?]
  case modified.unmodify q b t => cases b <;> rfl
  case arrayType.element => split <;> rfl
  case record.field k n ms i => cases ms[i]? <;> rfl

theorem select_ref {s : Shape} {sel : Selector} {child : Span}
    (hs : s.select? sel = some child) : child.typeId ∈ s.refs := by
  cases s <;> cases sel <;> simp [Shape.select?] at hs
  case modified.unmodify q b t =>
    cases b <;> simp at hs
    subst child; simp [Shape.refs, Shape.dependencies]
  case arrayType.element =>
    obtain ⟨_, rfl⟩ := hs
    simp [Shape.refs, Shape.dependencies]
  case record.field k n ms i =>
    obtain ⟨m, hm, rfl⟩ := hs
    exact List.mem_map.mpr ⟨m, List.mem_of_getElem? hm, rfl⟩

theorem descend_eq (hv : g.Valid) (ha : g.Agrees key abi) (outer : Span)
    (hi : outer.typeId < g.types.size) (path : List Selector) :
    Span.descend? abi (outer.rename key) path =
      (Span.descend? g.lookup outer path).map (Span.rename key) := by
  induction path generalizing outer with
  | nil =>
    have hs : g.lookup outer.typeId = some g.types[outer.typeId] := Array.getElem?_eq_getElem hi
    simp [Span.descend?, Span.rename, hs, agreesAt ha hs, bytes_rename, Function.comp_def]
  | cons sel path ih =>
    have hs : g.lookup outer.typeId = some g.types[outer.typeId] := Array.getElem?_eq_getElem hi
    simp only [Span.descend?, Span.rename, hs, agreesAt ha hs, bind, Option.bind_some,
      select_rename]
    cases hc : g.types[outer.typeId].select? sel with
    | none => rfl
    | some child =>
      simp only [Option.map_some, Option.bind_some, Span.rename]
      let bad :=
        outer.bitField = true ∨ child.width = 0 ∨ child.start + child.width > outer.width
      change (if bad then none else _) = Option.map _ (if bad then none else _)
      split
      · rfl
      · have hj := (entry hv hs).1 child.typeId (select_ref hc)
        exact ih (child.shift outer.start) hj

theorem project_eq {root expected : Nat} (h : g.Correct root key abi expected)
    (path : List Selector) :
    project? abi expected path = (project? g.lookup root path).map (Span.rename key) := by
  obtain ⟨hi, rfl, hv, ha⟩ := h
  have hs : g.lookup root = some g.types[root] := Array.getElem?_eq_getElem hi
  simp only [project?, hs, agreesAt ha hs, bind, Option.bind_some, bytes_rename]
  cases g.types[root].bytes with
  | none => rfl
  | some n =>
    simp only [Option.bind_some]
    split
    · rfl
    · exact descend_eq hv ha ⟨root, 0, 8 * n, false⟩ hi path

theorem descend_bounds {table : ABI} {outer result : Span} {path : List Selector}
    (hp : Span.descend? table outer path = some result) (hw : 0 < outer.width) :
    ((table result.typeId).bind Shape.bytes).isSome ∧
    0 < result.width ∧ outer.start ≤ result.start ∧
      result.start + result.width ≤ outer.start + outer.width := by
  induction path generalizing outer with
  | nil =>
    simp only [Span.descend?, Option.map_eq_some_iff] at hp
    obtain ⟨_, hsize, rfl⟩ := hp
    exact ⟨by simp [hsize], hw, Nat.le_refl _, Nat.le_refl _⟩
  | cons sel path ih =>
    simp only [Span.descend?, bind, Option.bind_eq_some_iff] at hp
    obtain ⟨shape, _, child, _, hp⟩ := hp
    split at hp
    · contradiction
    · have hpos : 0 < (child.shift outer.start).width := by simp [Span.shift]; omega
      obtain ⟨hsize, h⟩ := ih hp hpos
      refine ⟨hsize, ?_⟩
      simp only [Span.shift] at h
      omega

theorem bounds {table : ABI} {root : Nat} {path : List Selector} {result : Span}
    (hp : project? table root path = some result) :
    ∃ n, (table root).bind Shape.bytes = some n ∧
      ((table result.typeId).bind Shape.bytes).isSome ∧
      0 < result.width ∧ result.start + result.width ≤ 8 * n := by
  simp only [project?, bind, Option.bind_eq_some_iff] at hp
  obtain ⟨shape, hs, n, hn, hp⟩ := hp
  split at hp
  · contradiction
  · have hpos : 0 < 8 * n := by simp_all; omega
    obtain ⟨hsize, hwidth, _, hend⟩ := descend_bounds hp hpos
    exact ⟨n, by simp [hs, hn], hsize, hwidth, by simpa using hend⟩

end Silmaril.Proofs.Dwarf.Types.Selection
