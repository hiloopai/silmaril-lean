module

public import Silmaril.Wasm.Wax.Full.Correspondence.Interfaces.Thms
public import Silmaril.Wasm.Wax.Full.Correspondence.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Correspondence.Obstruction

public section

namespace Silmaril.Wasm.Wax.Full.Correspondence

/-- The tag and function get opposite implicit type indices in the two
backends. Production conversion rejects the valid projection. -/
theorem tagObstruction :
    let src := "tag e(i32);\nfn f() {}\n".toUTF8
    ∃ a c wat d, frontEnd {} src = .ok a ∧ Projects {} a c ∧
      Pipeline.compileWat {} .plain src = .ok wat ∧ CoreWat.textCore wat = some d ∧
      d ≠ c ∧ Wasm.Validation.ModuleValid c ∧ ¬ ∃ ast, Decompile.Convert.decompile c = .ok ast :=
  Proofs.Wasm.Wax.Full.Correspondence.tagObstruction

/-- A forward envelope containing this source cannot have an exact
production inverse. This obstruction depends on current tag support. -/
theorem noFullReverse {p : Profile} (f : Forward {} p)
    (inc : ∀ a, frontEnd {} "tag e(i32);\nfn f() {}\n".toUTF8 = .ok a → p.scope a) :
    ¬ Reverse p production :=
  Proofs.Wasm.Wax.Full.Correspondence.noFullReverse f inc

end Silmaril.Wasm.Wax.Full.Correspondence
