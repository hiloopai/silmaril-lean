module

public import Silmaril.Dwarf.Types.Defs

public section
namespace Silmaril.Proofs.Dwarf.Types

open Silmaril.Dwarf.Types

variable {g : Graph} {key : Nat → Nat} {abi : ABI} {root expected i : Nat} {s : Shape}

theorem legacy_iff (b : Legacy) (origin : BitOrigin) (start : Nat) :
    b.start? origin = some start ↔ b.Placed origin start := by
  cases origin <;> unfold Legacy.start? Legacy.Placed <;> split <;> simp_all <;> omega

theorem normalize_iff (a : MemberAttrs) (v : Nat) (o : BitOrigin)
    (n t : Nat) (m : Member) :
    a.normalize? v o n t = some m ↔ a.Places v o n t m := by
  cases m
  unfold MemberAttrs.normalize? MemberAttrs.Places MemberAttrs.Start
  cases a.bitOffset <;> cases a.bitSize <;> cases a.dataBitOffset <;>
    simp [bind, Option.bind_eq_some_iff, guard, legacy_iff] <;> grind

theorem validate_iff :
    g.validate root key abi expected = .ok () ↔ g.Correct root key abi expected := by
  unfold Graph.validate Graph.Correct
  grind

theorem entry (h : g.Valid) (hs : g.lookup i = some s) :
    (∀ j ∈ s.refs, j < g.types.size) ∧
    (∀ j ∈ s.dependencies, g.rank j < g.rank i) ∧ g.Layout s := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hs
  exact h ⟨i, hi⟩

theorem wellFounded (h : g.Valid) : WellFounded g.Depends := by
  apply Subrelation.wf _ (measure g.rank).wf
  rintro child parent ⟨shape, hs, he⟩
  exact (entry h hs).2.1 child he

theorem refs_rename (f : Nat → Nat) (shape : Shape) :
    (shape.rename f).refs = shape.refs.map f := by
  have aux (t : Option Nat) : (t.map f).toList = t.toList.map f := by cases t <;> rfl
  cases shape <;> simp [Shape.rename, Shape.refs, Shape.dependencies, aux, Function.comp_def]

theorem agreesAt (h : g.Agrees key abi) (hs : g.lookup i = some s) :
    abi (key i) = some (s.rename key) := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hs
  exact h ⟨i, hi⟩

theorem follow_eq (hv : g.Valid) (ha : g.Agrees key abi) (hi : i < g.types.size)
    (path : List Nat) :
    follow abi (key i) path = (follow g.lookup i path).map key := by
  induction path generalizing i with
  | nil =>
    have hs : g.lookup i = some g.types[i] := Array.getElem?_eq_getElem hi
    simp [follow, agreesAt ha hs, hs]
  | cons edge path ih =>
    have hs : g.lookup i = some g.types[i] := Array.getElem?_eq_getElem hi
    simp only [follow, hs, agreesAt ha hs, bind, Option.bind_some, refs_rename, List.getElem?_map]
    cases he : g.types[i].refs[edge]? with
    | none => rfl
    | some j =>
      exact ih ((entry hv hs).1 j (List.mem_of_getElem? he))

theorem member (hv : g.Valid) {k : RecordKind} {n : Nat} {ms : List Member} {m : Member}
    (hs : g.lookup i = some (.record k n ms)) (hm : m ∈ ms) :
    ∃ size, g.bytes m.typeId = some size ∧ 0 < size ∧ m.Fits n size := by
  obtain ⟨size, hsize, hpos, hfit⟩ := (entry hv hs).2.2.2.1 m hm
  exact ⟨size, by simpa using hsize, hpos, hfit⟩

end Silmaril.Proofs.Dwarf.Types
