module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Layout.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Join.Defs

@[expose] public section

/-! # The metadata-erased view

Three relations between target outputs are kept apart:

1. **Structural equality** is equality of `Output`s. It is lossless: payload, metadata
   (names, `target_features`, branch and compilation hints) and encoding choices all
   count. It is the default for round trips, and nothing here weakens it.
2. **The metadata-erased view** is the opt-in projection defined here.
   `Output.eraseMetadata` drops the metadata and the encoding choices, and
   `Module.eraseMetadata` drops what the payload can still carry that the `name`
   section or the hint metadata owns:
   * names inside the types (field, parameter and type names);
   * `hinted` wrappers in bodies.

   A statement made up to this view must say so explicitly.
3. **Parity with upstream's translation** is a separate question. The reference
   compiler's round trip reorders exports, drops declarative segments, permutes locals,
   fuses calls and refines casts (`docs/projects/wasm/wasm-wax-full-lowering.md`,
   "Round-trip normalization"). None of these rewrites is absorbed by the erased view
   or by any relation here. Each needs its own law, guarded by the domain where it holds.
-/

namespace Silmaril.Wasm.Wax.Full.Target

def FuncType.eraseNames {ι α : Type} (f : FuncType ι α) : FuncType ι α :=
  { f with params := f.params.map fun (_, t) => (none, t) }

def CompType.eraseNames {ι α : Type} : CompType ι α → CompType ι α
  | .func f => .func f.eraseNames
  | .struct fs => .struct (fs.map fun (_, t) => (none, t))
  | c => c

/-- Drop the names stored inside a recursion group. -/
def RecType.eraseNames (g : BRecType) : BRecType :=
  g.map fun (_, s) => (none, { s with typ := s.typ.eraseNames })

/-- Remove `hinted` wrappers from an expression. -/
def eraseHints (e : List BInstr) : List BInstr := (detachHints e).1

/-- The payload without type-embedded names and instruction hints. -/
def Module.eraseMetadata (m : Module) : Module :=
  { m with
    types := m.types.map RecType.eraseNames
    tables := m.tables.map fun t => { t with init := t.init.map eraseHints }
    globals := m.globals.map fun g => { g with init := eraseHints g.init }
    code := m.code.map fun c => { c with body := eraseHints c.body } }

/-- The metadata-erased view of an output: erased payload, no metadata, default
encoding. -/
def Output.eraseMetadata (o : Output) : Output :=
  { payload := o.payload.eraseMetadata }

end Silmaril.Wasm.Wax.Full.Target
