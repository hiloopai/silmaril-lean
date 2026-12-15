module

public import Silmaril.Wasm.Component.ForthEngine.Binary.Defs
public import Silmaril.Wasm.Component.Reference.Thms
import Silmaril.Proofs.Wasm.Component.ForthEngine.Binary

public section
namespace Silmaril.Wasm.ForthEngineComponent

open Component Component.Conformance Execution.ForthEngine

/-- For a representable word table, translating the binary AST can fail only
when the embedded Core decoder fails. -/
theorem toRef_ast (ws : Words.Table) (registered : Bool) (core : ByteArray)
    (h : ws.length < 2 ^ 32) :
    toRef (ast ws registered core) = component ws registered <$> ToRef.coreModule core :=
  Proofs.toRef_ast ws registered core h

/-- Any successful packaging encodes the specified AST. Its deployed bytes decode
to the checked component, which is valid under the Core 3.0 and P2 profiles. -/
theorem wrap_valid {ws : Words.Table} {registered : Bool} {core bytes : ByteArray}
    (h : wrap ws registered core = .ok bytes) :
    Component.Binary.encode (ast ws registered core) = some bytes ∧
    ∃ c ct, toRef (ast ws registered core) = .ok c ∧ decodeRef bytes = .ok c ∧
      Reference.check? .p2 c = .ok ct ∧ Reference.Valid .p2 c ct :=
  Proofs.wrap_valid h

/-- Both binaries decode, with exactly the supplied engine inside the
component and all methods lifting the same Core instance. -/
theorem wrap_contains {ws : Words.Table} {registered : Bool} {core bytes : ByteArray}
    (h : wrap ws registered core = .ok bytes) :
    ∃ m, Wasm.Binary.Core.decode? core = some m ∧ decodeRef bytes = .ok (component ws registered m) :=
  Proofs.wrap_contains h

/-- Apply the binary correspondence to a known Core module. -/
theorem wrap_decodes {ws : Words.Table} {registered : Bool} {core bytes : ByteArray} {m : Wasm.Module}
    (hw : wrap ws registered core = .ok bytes) (hm : Wasm.Binary.Core.decode? core = some m) :
    decodeRef bytes = .ok (component ws registered m) := by
  obtain ⟨_, h, d⟩ := wrap_contains hw
  exact Option.some.inj (h.symm.trans hm) ▸ d

end Silmaril.Wasm.ForthEngineComponent
