module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs

public section

/-! # The metadata-erased view: properties

Erasure keeps every index space, so indices in the module keep their meaning, and it
drops all metadata and encoding choices.
-/

namespace Silmaril.Wasm.Wax.Full.Target

theorem Module.imports_eraseMetadata (m : Module) : m.eraseMetadata.imports = m.imports := rfl

theorem Module.funcTypes_eraseMetadata (m : Module) :
    m.eraseMetadata.funcTypes = m.funcTypes := rfl

theorem Module.typeList_length_eraseMetadata (m : Module) :
    m.eraseMetadata.typeList.length = m.typeList.length := by
  simp [eraseMetadata, typeList, RecType.eraseNames, Function.comp_def]

theorem Module.code_length_eraseMetadata (m : Module) :
    m.eraseMetadata.code.length = m.code.length := by
  simp [eraseMetadata]

theorem Module.exports_eraseMetadata (m : Module) : m.eraseMetadata.exports = m.exports := rfl

theorem Output.metadata_eraseMetadata (o : Output) : o.eraseMetadata.metadata = {} := rfl

theorem Output.encoding_eraseMetadata (o : Output) : o.eraseMetadata.encoding = {} := rfl

end Silmaril.Wasm.Wax.Full.Target
