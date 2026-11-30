module

public import Silmaril.Wasm.Link.JcoRef.Fixture.Defs
public import Silmaril.Semantics.ModuleTranslation.Link.Defs
import Silmaril.Proofs.Wasm.Link.JcoRef.Fixture

/-! # Linking the scalar jco fixture

The transport is over static linking. The `--ref` read-back theorem gives the
empty-option canonical lifts and lowers of the scalar fragment. Core and WAC
share the import and export routing observed here. Runtime execution and
upstream JavaScript transpilation have their own semantics.
-/

@[expose] public section

namespace Silmaril.Wasm.Link.JcoRef.Fixture

open JcoTool
open Link
open Silmaril.Semantics.ModuleTranslation.Link (Forth guardInputs)

/-- Both local translations succeed on bytes produced by the existing fixture. -/
theorem translations :
    (providerBytes, provider) ∈ providerTranslation ∧ (socketBytes, socket) ∈ socketTranslation :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.translations

/-- The emitted component bytes have the reference layout checked by the jco readers. -/
theorem readback :
    RefSimple.readSimple providerBytes = .ok providerSimple ∧
      RefSimpleI.readSimpleI socketBytes = .ok socketSimple :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.readback

/-- The projected Core modules decode from the original fixture binaries. -/
theorem core_decode :
    Binary.Core.decode? dblCore = some provider.mod ∧ Binary.Core.decode? quadCore = some socket.mod :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.core_decode

/-- All four socket functions use one i32 argument and one i32 result at Core. -/
theorem flat_abi :
    socket.imports.map (fun (name, t) => (name, t.flat)) =
      [("double", ⟨[.int .i32], [.int .i32]⟩), ("is-odd", ⟨[.int .i32], [.int .i32]⟩)] ∧
      socket.exports.map (fun e => (e.name, e.ty.flat)) =
      [("quad", ⟨[.int .i32], [.int .i32]⟩), ("odd-double", ⟨[.int .i32], [.int .i32]⟩)] :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.flat_abi

/-- Component scalar signatures, lift export slots and WAC package keys. -/
theorem interface_maps :
    provider.imports = [] ∧
      provider.exports.map (fun e => (e.name, e.ty, e.core)) =
        [("double", ⟨[.u32], [.u32]⟩, 0), ("is-odd", ⟨[.u32], [.bool]⟩, 1)] ∧
      socket.imports = imported ∧
      socket.exports.map (fun e => (e.name, e.ty, e.core)) =
        [("quad", ⟨[.u32], [.u32]⟩, 0), ("odd-double", ⟨[.u32], [.bool]⟩, 1)] ∧
      packages.map Prod.fst = ["plug:socket", "plug:p0"] ∧
      provider.package.imports = [] ∧ provider.package.exports = [("double", dblKind), ("is-odd", oddKind)] ∧
      socket.package.imports = provider.package.exports ∧
      socket.package.exports = [("quad", dblKind), ("odd-double", oddKind)] :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.interface_maps

/-- The generated WAC plug document elaborates. -/
theorem component_link : ((providerBytes, socketBytes), graph) ∈ componentPlug document :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.component_link

/-- The WAC graph discharges both imports using exact provider aliases and publishes the socket exports. -/
theorem wac_maps :
    (Relational.Component.footprint graph).imports = [] ∧
      graph.opOf? 0 = some (.inst "plug:p0" [] []) ∧
      graph.opOf? 1 = some (.alias 0 "double") ∧
      graph.opOf? 2 = some (.alias 0 "is-odd") ∧
      graph.opOf? 3 = some (.inst "plug:socket" socket.package.imports [("double", 1), ("is-odd", 2)]) ∧
      (Relational.Component.footprint graph).exports =
        [("quad", 4, some dblKind), ("odd-double", 5, some oddKind)] :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.wac_maps

/-- The original Core implementations pass the checked two-module merge. -/
theorem core_link : ((provider, socket), merged) ∈ coreLink "env" :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.core_link

/-- The actual Core assembly has exact import types and these function indices. -/
theorem core_maps :
    ∃ w : GC.Recipe.Assembly "env" provider.mod socket.mod merged,
      ∃ fp, Relational.Core.footprint w = some fp ∧
        GC.resolveImportsExact? "env" provider.mod socket.mod w.providerType w.consumerType =
          some fp.relocation.imports ∧
        fp.consumer.imports.map (fun (i, _) => (i.moduleName, i.name)) =
          [("env", "double"), ("env", "is-odd")] ∧
        fp.relocation.imports = [⟨0⟩, ⟨1⟩] ∧
        fp.result.exports.map (fun (e, _) => (e.name, e.index)) =
          [("double", .func ⟨0⟩), ("is-odd", .func ⟨1⟩), ("quad", .func ⟨2⟩), ("odd-double", .func ⟨3⟩)] :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.core_maps

/-- The two checked link results project to the same closed static routing. -/
theorem matching : (graph, merged) ∈ sameRouting "env" provider socket :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.matching

/-- Link/translation transport on the existing pair of scalar component binaries. -/
theorem transport :
    Forth (guardInputs {(providerBytes, socketBytes)} (componentPlug document)) (coreLink "env")
      providerTranslation socketTranslation (sameRouting "env" provider socket) :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.transport

/-- Changing the component result to u32 leaves the Core module unchanged and WAC rejects the argument. -/
theorem mismatch :
    (mismatchedBytes, mismatchProvider) ∈ providerTranslation ∧
      mismatchProvider.mod = provider.mod ∧
      mismatchProvider.package.exports.lookup "is-odd" = some dblKind ∧
      Wac.elabDoc mismatchPackages document = .error (.mismatchedInstantiationArg "is-odd") ∧
      ∀ g, ((mismatchedBytes, socketBytes), g) ∉ componentPlug document :=
  Silmaril.Proofs.Wasm.Link.JcoRef.Fixture.mismatch

/-- Core linking still sees the same two modules in the mismatch case. -/
theorem mismatch_core_link : ((mismatchProvider, socket), merged) ∈ coreLink "env" := by
  change ((mismatchProvider.mod, socket.mod), merged) ∈ Relational.Core.link "env"
  rw [mismatch.2.1]
  exact core_link

end Silmaril.Wasm.Link.JcoRef.Fixture
