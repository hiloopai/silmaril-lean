module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # Export order: what `Convert.decompile` can reproduce

Production `Convert.decompile` writes each export as an attribute of the field it targets, so
recompiling its output lists the exports field by field: imports, then defined memories, then
defined globals, then defined functions (`Convert.loweredExports`). It therefore accepts a module only when the
module's export section already has that order, and rejects any other order with
`unsupported "export order not reproducible by field order"`.

The definitions here name the pieces of that check, with production's own arguments:
* `nfi m`, `ngi m`: the imported function and global counts, as `decompile` computes them;
* `fieldTargets m`: the export targets in field order, the list `loweredExports` walks;
* `exportKey e`: the `(name, index)` pair the check compares;
* `ExportsInFieldOrder m`: the check itself, as a proposition;
* `targetRank m x`: the position of the target `x` in `fieldTargets m`;
* `withFieldOrderExports m`: `m` with its export section replaced by `loweredExports`. It is a
  different Core module exactly when `m` fails the check (`withFieldOrderExports_eq_self_iff`).
  Byte-level difference is only shown on a concrete example (`ExportOrder.Tests`, `b = 7`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.ExportOrder

open Silmaril.Wasm

/-- The imported function count, as `Convert.decompile` computes it. -/
def nfi (m : Wasm.Module) : Nat := m.importedFunctions.length

/-- The imported global count, as `Convert.decompile` computes it. -/
def ngi (m : Wasm.Module) : Nat :=
  (m.imports.filter fun im => match im.type with | .global _ => true | _ => false).length

/-- The import targets: one function or global index per function or global import, in
import order. Table, memory and tag imports contribute nothing. -/
def importTargets (m : Wasm.Module) : List ExternIdx :=
  (m.imports.foldl (fun (acc : List ExternIdx × Nat × Nat) im =>
    let (xs, nf, ng) := acc
    match im.type with
    | .func _ => (xs ++ [.func ⟨Convert.idx nf⟩], nf + 1, ng)
    | .global _ => (xs ++ [.global ⟨Convert.idx ng⟩], nf, ng + 1)
    | _ => (xs, nf, ng)) ([], 0, 0)).1

/-- One memory target per defined memory, numbered from `0` (`Convert.loweredExports` numbers
them the same way). This models the supported domain, where imported and defined memories cannot coexist.
It is not the memory index space of an arbitrary module: with `k` memory imports, the `i`-th
defined memory has index `k + i`, and this list does not apply the `k` offset. Outside the
no-memory-import domain, membership in this list need not identify an actual defined memory:
`memory 0`, for example, is in the list whenever there is a defined memory, even if index `0`
is an imported memory. -/
def memTargets (m : Wasm.Module) : List ExternIdx :=
  (List.range m.memories.length).map fun i => ExternIdx.memory ⟨Convert.idx i⟩

/-- The export targets in field order: imports, defined memories, defined globals, defined
functions. -/
def fieldTargets (m : Wasm.Module) : List ExternIdx :=
  importTargets m ++ memTargets m ++
    (List.range m.globals.length).map (fun i => ExternIdx.global ⟨Convert.idx (ngi m + i)⟩) ++
    (List.range m.funcs.length).map (fun i => ExternIdx.func ⟨Convert.idx (nfi m + i)⟩)

/-- The pair the export-order check compares. -/
def exportKey (e : Export) : String × ExternIdx := (e.name, e.index)

/-- **The export-order check** of `Convert.decompile`, with its own `nfi` and `ngi`. -/
def ExportsInFieldOrder (m : Wasm.Module) : Prop :=
  (Convert.loweredExports m (nfi m) (ngi m)).map exportKey = m.exports.map exportKey

instance (m : Wasm.Module) : Decidable (ExportsInFieldOrder m) :=
  inferInstanceAs (Decidable (_ = _))

/-- The position of a target in field order (`(fieldTargets m).length` if it is absent). -/
def targetRank (m : Wasm.Module) (x : ExternIdx) : Nat := (fieldTargets m).idxOf x

/-- `m` with its exports in field order: the export section `loweredExports` produces. -/
def withFieldOrderExports (m : Wasm.Module) : Wasm.Module :=
  { m with exports := Convert.loweredExports m (nfi m) (ngi m) }

end Silmaril.Wasm.Wax.Full.Decompile.ExportOrder
