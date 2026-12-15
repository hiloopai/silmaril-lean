module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Build.Bytes

/-! # Validation and exact Core read-back for the resident Forth engine -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module

variable {b : Bounds} {ws : Words.Table} {reg : Bool} {pages : Option Nat}
  {m : Wasm.Module} {bs : ByteArray}

/-- Neither the linear memory nor the registration table crosses the module interface. -/
theorem engine_interface (b : Bounds) (ws : Words.Table) (reg : Bool) (pages : Option Nat) :
    (engine b ws reg pages).start = none ∧
    (engine b ws reg pages).memories = [memory pages] ∧
    (∀ im ∈ (engine b ws reg pages).imports, ∃ ty, im.type = .func ty) ∧
    (∀ e ∈ (engine b ws reg pages).exports, ∃ i, e.index = .func i) :=
  Proofs.engine_interface b ws reg pages

theorem checkConfig_iff :
    checkConfig b ws reg pages = .ok () ↔ b.valid ∧
      (1 ≤ pages.getD 65536 ∧ pages.getD 65536 ≤ 65536) ∧
      ws.length + (if reg then 11 else 10) ≤ 2^32 ∧ Words.check ws = .ok () :=
  Proofs.checkConfig_iff

theorem build_iff :
    build b ws reg pages = .ok m ↔ checkConfig b ws reg pages = .ok () ∧
      m = engine b ws reg pages ∧ (Validation.validate? m).isSome :=
  Proofs.build_iff

theorem build_valid (h : build b ws reg pages = .ok m) : Validation.ModuleValid m :=
  Validation.validate_sound (build_iff.mp h).2.2

theorem emit_build (h : emit b ws reg pages = .ok bs) :
    build b ws reg pages = .ok (engine b ws reg pages) := (Proofs.emit_parts h).1

theorem emit_encodes (h : emit b ws reg pages = .ok bs) :
    Binary.Core.Encodes bs.data.toList (engine b ws reg pages) :=
  Binaryen.Exe.encodeModule?_sound (Proofs.emit_parts h).2

/-- Exact read-back including all imports, types, bodies, memory limits
and the optional table and segment. No locals-limit premise is needed. -/
theorem emit_decode (h : emit b ws reg pages = .ok bs) :
    Binary.Core.decode? bs = some (engine b ws reg pages) :=
  Binary.Core.decode?_complete (emit_encodes h) (Proofs.locals b ws reg pages)

theorem emit_valid (h : emit b ws reg pages = .ok bs) :
    Validation.ModuleValid (engine b ws reg pages) := build_valid (emit_build h)

end Silmaril.Wasm.Execution.ForthEngine.Module
