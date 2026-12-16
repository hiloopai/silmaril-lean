module

public import Silmaril.Dwarf.Types.Defs
import Silmaril.Proofs.Dwarf.Types.Correctness
import Silmaril.Proofs.Dwarf.Types.Projection

/-! # Static layout and independent ABI correspondence -/

public section
namespace Silmaril.Dwarf.Types

variable {g : Graph} {key : Nat → Nat} {abi : ABI} {root expected i : Nat} {s : Shape}

/-- Characterize both legacy bit numbering conventions without truncated subtraction. -/
theorem Legacy.start?_iff (b : Legacy) (origin : BitOrigin) (start : Nat) :
    b.start? origin = some start ↔ b.Placed origin start :=
  Proofs.Dwarf.Types.legacy_iff b origin start

/-- Constant member normalization is exact for the versioned static placement relation. -/
theorem MemberAttrs.normalize?_iff (a : MemberAttrs) (v : Nat) (o : BitOrigin)
    (n t : Nat) (m : Member) :
    a.normalize? v o n t = some m ↔ a.Places v o n t m :=
  Proofs.Dwarf.Types.normalize_iff a v o n t m

/-- Inferring ranks preserves every resolved entity and reference. -/
theorem Graph.lookup_ofTypes (types : Array Shape) (index : Nat) :
    (Graph.ofTypes types).lookup index = types[index]? := rfl

/-- Success is equivalent to rooted agreement and static validity of all entries. -/
theorem Graph.validate_iff :
    g.validate root key abi expected = .ok () ↔ g.Correct root key abi expected :=
  Proofs.Dwarf.Types.validate_iff

/-- Every reference resolves and every storage dependency decreases in rank. -/
theorem Graph.Valid.entry (h : g.Valid) (hs : g.lookup i = some s) :
    (∀ j ∈ s.refs, j < g.types.size) ∧
    (∀ j ∈ s.dependencies, g.rank j < g.rank i) ∧ g.Layout s :=
  Proofs.Dwarf.Types.entry h hs

/-- Layout can be traversed by well-founded recursion, even in a recursive type graph. -/
theorem Graph.Valid.wellFounded (h : g.Valid) : WellFounded g.Depends :=
  Proofs.Dwarf.Types.wellFounded h

/-- The checked span fits in its containing record and in the referenced type's storage. -/
theorem Graph.Valid.member (hv : g.Valid) {k : RecordKind} {n : Nat}
    {ms : List Member} {m : Member} (hs : g.lookup i = some (.record k n ms)) (hm : m ∈ ms) :
    ∃ size, g.bytes m.typeId = some size ∧ 0 < size ∧ m.Fits n size :=
  Proofs.Dwarf.Types.member hv hs hm

/-- Renaming preserves the order of all references. -/
theorem Shape.refs_rename (f : Nat → Nat) (shape : Shape) :
    (shape.rename f).refs = shape.refs.map f :=
  Proofs.Dwarf.Types.refs_rename f shape

/-- The compiler must provide the whole observation at the corresponding key. -/
theorem Graph.Agrees.entry (h : g.Agrees key abi) (hs : g.lookup i = some s) :
    abi (key i) = some (s.rename key) :=
  Proofs.Dwarf.Types.agreesAt h hs

/-- At the independently chosen IR root, every finite traversal agrees, including failures. -/
theorem Graph.Correct.follow_eq (h : g.Correct root key abi expected) (path : List Nat) :
    follow abi expected path = (follow g.lookup root path).map key := by
  rw [← h.2.1]
  exact Proofs.Dwarf.Types.follow_eq h.2.2.1 h.2.2.2 h.1 path

/-- Every successful projection has positive width and fits inside the root. -/
theorem project?_bounds {table : ABI} {path : List Selector} {result : Span}
    (hp : project? table root path = some result) :
    ∃ n, (table root).bind Shape.bytes = some n ∧
      ((table result.typeId).bind Shape.bytes).isSome ∧
      0 < result.width ∧ result.start + result.width ≤ 8 * n :=
  Proofs.Dwarf.Types.Selection.bounds hp

/-- Every nested selection agrees on failure or on type, offset, width and bit-field status. -/
theorem Graph.Correct.project_eq (h : g.Correct root key abi expected) (path : List Selector) :
    project? abi expected path = (project? g.lookup root path).map (Span.rename key) :=
  Proofs.Dwarf.Types.Selection.project_eq h path

end Silmaril.Dwarf.Types
