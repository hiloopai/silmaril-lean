module

public import Silmaril.Wasm.Wax.Full.Scoped.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyDefs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Correspondence.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyThms

public section

namespace Silmaril.Wasm.Wax.Full.Scoped

open Decompile ExportOrder
open Decompile.Param.NumericBody (Family)

/-- Reuse the production arrow for any scoped term with both projections in the
ordered family. Location relocation is needed only to recognize its source shape. -/
theorem agreement_of_family {h} (m : Module h) (fs : Family)
    (size : fs.length ≤ 2 ^ 32) (names : (fs.map Prod.fst).Nodup) (typed : fs.Typed)
    (source : relocModule Loc.dummy m.erase = fs.ast)
    (target : withFieldOrderExports m.compile.erase = fs.core) :
    FieldCommutes m ∧ Pipeline.openConds m.erase = [] ∧
      Correspondence.Projects {} m.erase (withFieldOrderExports m.compile.erase) := by
  obtain ⟨closed, _, out, _, _, pipe, core, _, eq, _⟩ := fs.compile size names typed source
  rw [FieldCommutes, target]
  exact ⟨eq, closed, out, _, pipe, core⟩

end Silmaril.Wasm.Wax.Full.Scoped
