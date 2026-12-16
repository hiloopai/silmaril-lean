module

public import Silmaril.Wasm.Validation.Intrinsic.Numeric.Defs
public import Silmaril.Wasm.Validation.Check.Validate

public section

namespace Silmaril.Wasm.Validation.Intrinsic.Numeric

/-- Only declarations need checking. Function bodies are constructed intrinsically. -/
theorem Ready.ofChecks {h : Header}
    (ts : defaultCheckers.types? {} h.sections.types = some (h.table.map Signature.closed))
    (im : h.sections.imports.mapM (defaultCheckers.import? { types := h.table.map Signature.closed })
      = some h.interface.imports)
    (ex : h.sections.exports.mapM (defaultCheckers.export? h.context) = some h.interface.exports)
    (names : (h.sections.exports.map Export.name).Nodup) : Ready h :=
  ⟨defaultCheckers_sound.types ts, List.mapM_some_forall₂ defaultCheckers_sound.import_ im,
    List.mapM_some_forall₂ defaultCheckers_sound.export_ ex, names⟩

end Silmaril.Wasm.Validation.Intrinsic.Numeric
