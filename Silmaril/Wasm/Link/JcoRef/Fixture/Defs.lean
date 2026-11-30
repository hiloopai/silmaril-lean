module

public import Silmaril.Wasm.Link.JcoRef.Defs
public import Silmaril.Wasm.Binary.Core.Decode
public import Silmaril.Data.IncludeBytes

/-! # The existing `refsimple/dbl` and `refsimple/quad` packages -/

@[expose] public section

namespace Silmaril.Wasm.Link.JcoRef.Fixture

open Component (Iface)
open Component.Reference (Simple SimpleI SimpleExport)

def dblCore : ByteArray :=
  include_bytes "../../../../../tools/wasm-jco/tests/refsimple/dbl.core.wasm"

def quadCore : ByteArray :=
  include_bytes "../../../../../tools/wasm-jco/tests/refsimple/quad.core.wasm"

/-- The checked-in outputs of the existing `wasm-jco new --ref` fixture.
The fixture driver regenerates and compares these bytes. -/
def providerBytes : ByteArray :=
  include_bytes "../../../../../tools/wasm-jco/tests/refsimple/dbl.ref.wasm"

def socketBytes : ByteArray :=
  include_bytes "../../../../../tools/wasm-jco/tests/refsimple/quad.ref.wasm"

/-- The output of the same provider command with `is-odd` retyped to return u32.
Its Core signature remains `i32 → i32`. -/
def mismatchedBytes : ByteArray :=
  include_bytes "../../../../../tools/wasm-jco/tests/refsimple/dbl-retyped.ref.wasm"

def imported : Iface := [("double", ⟨[.u32], [.u32]⟩), ("is-odd", ⟨[.u32], [.bool]⟩)]

def exported : Iface := [("quad", ⟨[.u32], [.u32]⟩), ("odd-double", ⟨[.u32], [.bool]⟩)]

def dblKind : Wac.Kind := .func ⟨false, [("a", .prim .u32)], some (.prim .u32)⟩

def oddKind : Wac.Kind := .func ⟨false, [("a", .prim .u32)], some (.prim .bool)⟩

def lifts (fs : Iface) : List SimpleExport :=
  fs.zipIdx.map fun ((name, ty), i) => ⟨name, ty, i⟩

def providerPackage : Wac.PkgType :=
  { exports := [("double", dblKind), ("is-odd", oddKind)] }

def socketPackage : Wac.PkgType :=
  { imports := providerPackage.exports, exports := [("quad", dblKind), ("odd-double", oddKind)] }

def mismatchPackage : Wac.PkgType :=
  { exports := [("double", dblKind), ("is-odd", dblKind)] }

def retyped : Iface := [("double", ⟨[.u32], [.u32]⟩), ("is-odd", ⟨[.u32], [.u32]⟩)]

def flatType : RecType :=
  ⟨[⟨true, [], .func ⟨[.num (.int .i32)], [.num (.int .i32)]⟩⟩]⟩

/-- The decoded Core modules. The proof checks them against the fixture bytes. -/
def dblModule : Module where
  types := [flatType]
  funcs := [
    ⟨⟨0⟩, [], [.localGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .shl]⟩,
    ⟨⟨0⟩, [], [.localGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .and]⟩]
  exports := [⟨"double", .func ⟨0⟩⟩, ⟨"is-odd", .func ⟨1⟩⟩]

def quadModule : Module where
  types := [flatType]
  imports := [⟨"env", "double", .func ⟨0⟩⟩, ⟨"env", "is-odd", .func ⟨0⟩⟩]
  funcs := [
    ⟨⟨0⟩, [], [.localGet ⟨0⟩, .call ⟨0⟩, .call ⟨0⟩]⟩,
    ⟨⟨0⟩, [], [.localGet ⟨0⟩, .call ⟨0⟩, .call ⟨1⟩]⟩]
  exports := [⟨"quad", .func ⟨2⟩⟩, ⟨"odd-double", .func ⟨3⟩⟩]

/-- The expected read-back data, checked against the pinned artifacts in the proofs. -/
def providerSimple : Simple :=
  ⟨⟨dblModule, imported.map fun (name, ty) => (name, ty.flat)⟩,
    lifts imported⟩

def socketSimple : SimpleI :=
  ⟨⟨quadModule, imported.map fun (name, ty) => (name, ty.flat),
    exported.map fun (name, ty) => (name, ty.flat)⟩, imported, lifts exported⟩

def mismatchSimple : Simple := { providerSimple with exports := lifts retyped }

def provider : Projection := providerProjection providerPackage providerSimple

def socket : Projection := socketProjection socketPackage socketSimple

def mismatchProvider : Projection := providerProjection mismatchPackage mismatchSimple

/-- The AST of the plug document for this pair, using the existing WAC
package keys. Both arguments are explicit, including in the mismatch case. -/
def document : Wac.Syntax.Document := {
  pkg := ⟨"plug:composition", none⟩
  stmts := [
    .let "p0" (.new ⟨"plug:p0", none⟩ [.fill]),
    .let "socket" (.new ⟨"plug:socket", none⟩ [
      .named (.str "double") (.namedAccess (.ident "p0") "double"),
      .named (.str "is-odd") (.namedAccess (.ident "p0") "is-odd"), .fill]),
    .export (.namedAccess (.ident "socket") "quad") .none,
    .export (.namedAccess (.ident "socket") "odd-double") .none] }

def packages : Wac.PkgEnv :=
  plugRegistry socketPackage providerPackage

def mismatchPackages : Wac.PkgEnv :=
  plugRegistry socketPackage mismatchPackage

def graph : Wac.CGraph :=
  (Wac.elabDoc packages document).toOption.getD {}

def merged : Module where
  types := dblModule.types ++ quadModule.types
  funcs := dblModule.funcs ++ quadModule.funcs.map (fun f => { f with type := ⟨1⟩ })
  exports := dblModule.exports ++ quadModule.exports

def routing : Routing :=
  ⟨[("double", "double"), ("is-odd", "is-odd")],
    [("quad", "quad"), ("odd-double", "odd-double")]⟩

end Silmaril.Wasm.Link.JcoRef.Fixture
