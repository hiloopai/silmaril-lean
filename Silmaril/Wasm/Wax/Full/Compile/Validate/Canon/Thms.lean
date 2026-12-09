module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Subtype.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Canon.Explicit

public section

/-! # The invariant of `canonTable`

`canonTable` (`Subtype.Defs`) folds `canonStep` over the recursion groups. Its invariant,
proved in `Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Canon` (`inv_canonTable`,
`locate`), is restated here over production names only, for use by other topics. That proof
module's `flat` and `refAt` are rewritten to explicit terms in
`Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Canon.Explicit`:

* `canonTable_size`: one class per defined type;
* `canonTable_group`: for a group `g` at base `b` (the number of types before it), the fold
  stores `g`'s key (its members with references mapped: earlier types to their class
  `.canon`, own-group types to `.inner` by position, types at or past the group's end to
  `.bad`) at some class id `gid`, and gives `g`'s members the classes `(gid, q)` by position `q`;
* `canonTable_locate`: every defined type lies in some group of the section, at its
  offset from the group's base.

These are restatements; no `Canon` proof is repeated and `Canon`'s proof module is
unchanged.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- `canonTable` gives one class per defined type. -/
theorem canonTable_size (G : List BRecType) :
    (canonTable G).size = (G.flatMap fun g => g.toList.map (·.2)).length :=
  Proofs.Wasm.Wax.Full.Compile.Validate.CanonExplicit.canonTable_size G

/-- **The invariant of `canonTable`**, for one group `g` at base `b`: its key is stored at a
class id `gid`, and its members get the classes `(gid, q)`. -/
theorem canonTable_group {G L R : List BRecType} {g : BRecType} (h : G = L ++ g :: R) :
    let b := (L.flatMap fun g => g.toList.map (·.2)).length
    ∃ gid, (G.foldl canonStep {}).keys[gid]? =
        some (g.toList.map fun p => mapSub (fun y =>
          if y < b then CIdx.canon (canonTable G)[y]!.1 (canonTable G)[y]!.2
          else if y < b + g.size then .inner (y - b) else .bad y) p.2) ∧
      ∀ q < g.size, (canonTable G)[b + q]? = some (gid, q) :=
  Proofs.Wasm.Wax.Full.Compile.Validate.CanonExplicit.canonTable_group h

/-- Every defined type lies in a group of the section, at its offset from the group's base. -/
theorem canonTable_locate (G : List BRecType) (x : Nat)
    (hx : x < (G.flatMap fun g => g.toList.map (·.2)).length) :
    ∃ L g R, G = L ++ g :: R ∧ (L.flatMap fun g => g.toList.map (·.2)).length ≤ x ∧
      x < (L.flatMap fun g => g.toList.map (·.2)).length + g.size ∧
      (G.flatMap fun g => g.toList.map (·.2))[x]? =
        (g.toList.map (·.2))[x - (L.flatMap fun g => g.toList.map (·.2)).length]? :=
  Proofs.Wasm.Wax.Full.Compile.Validate.CanonExplicit.canonTable_locate G x hx

end Silmaril.Wasm.Wax.Full.Validate
