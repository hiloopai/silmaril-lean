module

public import Silmaril.Wasm.Binary.Names.Defs
import Silmaril.Proofs.Wasm.Binary.Names

@[expose] public section

/-! # What the `name` section reader guarantees

* Whatever it reports, every subsection `readNameData` keeps is a well-formed
  `namesubsection` of its id's shape, and the kept ids are strictly increasing, so each
  index space comes from at most one subsection and every name map has distinct indices.
* With no issues, the whole payload is exactly a `NameData` (the Core 3.0 grammar extended
  with subsections 3 and 5–9) of the kept subsections, and a `standard` report is a
  `StandardNameData`.

These are soundness statements. Completeness (the grammar's payloads read with no issues)
is checked on fixtures in `Tests.lean`, not proved.
-/

namespace Silmaril.Wasm.Binary.Names

open Silmaril.Wasm.Binary

/-- Every kept subsection is well formed, and the kept ids strictly increase. -/
theorem readNameData_good {p : ByteArray} {r : Report} (h : readNameData p = .ok r) :
    r.entries.Pairwise (fun a b => a.1 < b.1) ∧ ∀ e ∈ r.entries, ∃ b, Subsection b e :=
  Proofs.Wasm.Binary.Names.readNameData_good h

/-- With no issues, the payload is the `NameData` of the kept subsections. -/
theorem readNameData_clean {p : ByteArray} {r : Report} (h : readNameData p = .ok r)
    (hi : r.issues = []) : NameData p.data.toList r.entries :=
  Proofs.Wasm.Binary.Names.readNameData_clean h hi

/-- A `standard` report is a Core 3.0 `name` section payload. -/
theorem readNameData_standard {p : ByteArray} {r : Report} (h : readNameData p = .ok r)
    (hc : r.conformance = .standard) : StandardNameData p.data.toList r.entries :=
  Proofs.Wasm.Binary.Names.readNameData_standard h hc

end Silmaril.Wasm.Binary.Names
