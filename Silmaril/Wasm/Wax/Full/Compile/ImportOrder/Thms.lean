module

public import Silmaril.Wasm.Wax.Full.Compile.ImportOrder.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportOrder.Stage
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportOrder.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportOrder.Resolve

public section

/-! # Export order through production Wax lowering and resolution

The definition precedes the braced import block in `source`. Moving imports
to the front takes inline exports along. A compact group has no inline
export slot, so its standalone exports stay behind the definition.

The AST has no feature annotations. The pipeline option selects compact
lowering only for at least two items. The resolver encoding flag alone
cannot change export order once the fields are staged.
-/

namespace Silmaril.Wasm.Wax.Full.Compile.ImportOrder

variable (g : String) (xs : List Row)

/-- Lowering a braced block in either field pass appends its imports and
any standalone exports to the existing output. -/
theorem lowerBlock (C : Lower.FieldCtx) (s : Lower.FieldState) :
    (Lower.lowerFields C [sourceBlock xs] s).map (fun t => (t.out, t.name)) =
      .ok (s.out ++ block (grouped C xs) xs, s.name) :=
  Proofs.Wasm.Wax.Full.Compile.ImportOrder.lowerBlock xs C s

/-- The guarded reorder pass moves only the import fields across the definition. -/
theorem reorder (compact : Bool) :
    Lower.reorderGuarded (defined g :: block compact xs) = (staged compact g xs).fields :=
  Proofs.Wasm.Wax.Full.Compile.ImportOrder.reorder g xs compact

/-- Both field passes and module checks succeed for distinct names. -/
theorem lower (c : Bool) (fs : List (Feature × Bool)) (h : (xs.map Row.name ++ [g]).Nodup) :
    Lower.lowerModule (source g xs) { compactImports := c, features := fs } =
      .ok (staged (c && decide (xs.length ≥ 2)) g xs) :=
  Proofs.Wasm.Wax.Full.Compile.ImportOrder.lower g xs c fs h

/-- In either staged module even a private row occupies its own global slot.
Uniqueness covers every import identifier and the defined global together. -/
theorem resolveAt (compact : Bool) (before after : List Row) (r : Row)
    (h : ((before ++ r :: after).map Row.name ++ [g]).Nodup) :
    ((Resolve.spaces (staged compact g (before ++ r :: after)).fields).bind fun e =>
      e.globals.resolve "export target" (.id r.name)) = .ok before.length :=
  Proofs.Wasm.Wax.Full.Compile.ImportOrder.resolveAt g compact before after r h

/-- Split within the one block. The suffix starts one slot beyond the entire
prefix even when the selected row produces no export. -/
theorem reexports_split (before after : List Row) (r : Row) :
    reexports (before ++ r :: after) =
      reexports before ++ (if r.visible then [⟨r.name, .global, before.length⟩] else []) ++
      reexports after (before.length + 1) := by
  cases h : r.visible <;> simp [reexports, List.zipIdx_append, h]

/-- Private imports advance the global counter too. Compact siblings recover
their original positions by symbolic lookup in the full global space. -/
theorem resolve (compact : Bool) (opts : Resolve.Options) (h : (xs.map Row.name ++ [g]).Nodup) :
    (Resolve.module_ opts (staged compact g xs)).map (·.payload.exports) =
      .ok (expected compact g xs) :=
  Proofs.Wasm.Wax.Full.Compile.ImportOrder.resolve g xs compact opts h

/-- Exact export records, including names, kinds and indices, through the
two production stages used by `Pipeline.toOutput` before target validation. -/
theorem exportOrder (o : Options) (h : (xs.map Row.name ++ [g]).Nodup) :
    ((Lower.lowerModule (source g xs) (Pipeline.moduleOptions o)).bind
      (Resolve.module_ (Pipeline.resolveOptions o))).map (·.payload.exports) =
      .ok (expected (o.featureEnabled .compactImportSection && decide (xs.length ≥ 2)) g xs) := by
  rw [Pipeline.moduleOptions, lower g xs _ _ h]
  exact resolve g xs _ _ h

end Silmaril.Wasm.Wax.Full.Compile.ImportOrder
