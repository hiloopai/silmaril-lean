module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Binary.Core.Canonical.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemSizeGrow

@[expose] public section

/-! # Module output and plain binary round trips for memory size and growth

The function takes no parameters and returns the address type. Its body reads a memory
size and applies zero or more grows. Each index is checked against the ordered list of
defined memories. The Core encoder additionally needs the count and section sizes to fit.

`expression_roundTrip` starts with the expression in the decompiled AST. It uses the
registered elaborator and lowerer, then instruction resolution and Core projection.
`project_resolved` places that code in the stated plain module layout.

`MemSizeGrowParse` reads the rendered module up to locations. `MemSizeGrowCompile`
uses `located_function` with the environments established by the production module
drivers to prove the source round trip. The byte theorems below use the plain layout.
Custom sections from `Pipeline.compile` and runtime semantics are outside their scope. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow

open Silmaril.Wasm.Wax.Full

variable (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)

theorem render_body : Render.stmts 1 [e.wax] = .ok ("    " ++ e.text ++ ";\n") :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.stmts e

theorem render_source : Render.render (ast ms a e) = .ok (source ms a e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.render ms a e

/-- Validation, exact module fields and exact rendered source. -/
theorem module_output (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) :
    Wasm.Validation.validate? (core ms a e) = some ⟨[], []⟩ ∧
    Convert.decompile (core ms a e) = .ok (ast ms a e) ∧
    Render.render (ast ms a e) = .ok (source ms a e) :=
  ⟨Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.validate ms a e hv ht,
   Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.decompile ms a e hv ht,
   Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.render ms a e⟩

/-- The sole expression in `fnDecl` produces one cell of the declared width and compiles
to exactly the original instruction list. The environments specify memory bindings and
there are no shadowing locals. Lowering and resolution leave their states unchanged. -/
theorem expression_roundTrip (ht : e.Typed ms a) (fr : List (String × String × Bool)) (cd : Bool)
    (env : Elab.ModuleEnv) (s : Elab.State) (hl : s.locals = [])
    (hb : (Elab.Memory.Env.ofModule env).memories = bindings ms)
    (renv : Resolve.Env) (hs : renv.memories = space ms) (ls : Resolve.Labels) :
    ∃ i t k, Elab.elabWith (Elab.configWith fr cd) e.wax env s = .ok (i, t) ∧
      i.info.cells = #[k] ∧ t.store.get k = .valtype (Elab.Memory.addrType (MemPlain.waxAddr a)) ∧
      (∀ L, Lower.lowerWith (Lower.lanesWith L) i = pure (symbolic e)) ∧
      Resolve.instrs renv ls (symbolic e) = pure (resolved e) ∧
      Bridge.toCoreInstrs (resolved e) = .ok e.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.expression_roundTrip ms a e ht fr cd env s hl hb renv hs ls

/-- The zero-parameter function at its actual source locations. The result check
succeeds, and lowering the typed statement leaves the local allocator unchanged. -/
theorem located_function (ht : e.Typed ms a) (i : Instr Loc) (hi : relocInstr Loc.dummy i = e.wax)
    (fr : List (String × String × Bool)) (cd : Bool) (env : Elab.ModuleEnv)
    (hb : (Elab.Memory.Env.ofModule env).memories = bindings ms) (loc : Loc) :
    ∃ y store, Elab.run env (Elab.elabFuncWith (Elab.configWith fr cd) [] (signature a).results [i] loc) =
      .ok ([y], store) ∧ ∀ L, Lower.lowerWith (Lower.lanesWith L) y = pure (symbolic e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.located_function ms a e ht i hi fr cd env hb loc

/-- Ordered bindings suffice to recover the indexed instructions in any resolver state. -/
theorem resolve_body (ht : e.Typed ms a) (env : Resolve.Env) (hs : env.memories = space ms)
    (ls : Resolve.Labels) : Resolve.instrs env ls (symbolic e) = pure (resolved e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.resolve ms a e ht env hs ls

/-- Projection and embedding agree on the entire explicit payload in the plain layout. -/
theorem project_resolved :
    Bridge.toCoreModule (payload ms a (resolved e)) =
      .ok (core ms a e, Bridge.Layout.plain (core ms a e)) ∧
    Bridge.toTarget (core ms a e) = .ok (payload ms a (resolved e)) :=
  let h := Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.project ms a e
  ⟨h, Bridge.toTargetModule_toCoreModule h⟩

/-- The body projects to the original Core instructions. -/
theorem project_body : Bridge.toCoreInstrs (resolved e) = .ok e.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.bridge e

/-- Both writers emit the same opcodes, unsigned LEB128 indices and final end opcode. -/
theorem expression_bytes :
    Binary.Decode.Emits (Binary.expr (resolved e)) (e.bytes ++ [0x0b]) ∧
      Wasm.Binaryen.Exe.encExpr e.code = .ok (e.bytes ++ [0x0b]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.expression_bytes e

/-- The Core encoder and the plain Wax writer emit exactly the same module bytes.
Every accepted encoding of this module decompiles to the same AST and normalizes
to those bytes, even when the input contained custom sections. -/
theorem bytes_output (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (hb : Fits ms e) :
    let bs := fileBytes ms a e
    Wasm.Binaryen.Exe.encodeModule? (core ms a e) = .ok bs ∧
    Binary.moduleBytes (payload ms a (resolved e)) = .ok ⟨bs.toArray⟩ ∧
    Bridge.encodeCore (core ms a e) = .ok ⟨bs.toArray⟩ ∧
    Wasm.Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (core ms a e) ∧
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ast ms a e) ∧
    ∀ b, Wasm.Binary.Core.Decode.decodeModule b = .ok (core ms a e) →
      Convert.decompileBytes b = .ok (ast ms a e) ∧ Wasm.Binary.Core.canonical? b = some bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.bytes ms a e hv ht hb

/-- The checked writer succeeds in the plain layout. Reading its bytes recovers the
entire resolved payload. -/
theorem payload_roundTrip (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (hb : Fits ms e) :
    let t := payload ms a (resolved e)
    let b := ByteArray.mk (fileBytes ms a e).toArray
    Bridge.encodeChecked { payload := t } = .ok b ∧ Bridge.decodeTarget b = .ok t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.payload_roundTrip ms a e hv ht hb

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow
