module

public import Silmaril.Wasm.Component.ForthEngine.Engine.Link
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms
import Silmaril.Proofs.Wasm.Component.ForthEngine.Engine.Providers

/-! # Concrete arithmetic dictionary links for the resident engine -/

public section
namespace Silmaril.Wasm.ForthEngineComponent
open Execution.ForthEngine Component.Validation

variable {b : Bounds} {reg : Bool} {pages : Option Nat} {core : ByteArray}

/-- Both arithmetic dictionaries occupy the same Component import. -/
theorem provider_names : providers Providers.table = [("dict-0", "dict")] :=
  Proofs.provider_names

/-- The generated module import has the exact Core 3.0 module type of
both supplied dictionaries, with all export names and signatures. -/
theorem provider_matches (sx : Signedness) (outer : List (Ctx Core3Extern)) :
    ∃ mt, checkCoreModuleType? core3Hooks outer (providerDecls Providers.table "dict") = .ok mt ∧
      core3ModuleType? (Providers.module sx) = some mt :=
  Proofs.provider_matches sx outer

/-- After successful emission, either arithmetic dictionary links as
`dict-0` in both registration modes. The addresses in the engine point
to the actual provider bodies, including the two-result `/mod`. -/
theorem Link.provider_exists (sx : Signedness)
    (he : Module.emit b Providers.table reg pages = .ok core) :
    ∃ d : Link Providers.table reg (Module.engine b Providers.table reg pages)
      [("dict-0", .coreModule (Providers.module sx))],
      d.imports = (Providers.addresses 0).map .func ∧
      Providers.addresses 0 <+: d.inst.funcs ∧ Providers.Installed sx d.store 0 ∧
      Words.Installed d.store d.inst Providers.table :=
  Proofs.provider_exists sx he

end Silmaril.Wasm.ForthEngineComponent
