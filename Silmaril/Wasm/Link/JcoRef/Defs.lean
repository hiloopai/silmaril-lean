module

public import Silmaril.Wasm.Link.Relational.Defs
public import Silmaril.Wasm.JcoTool.RefSimpleI.Defs
public import Silmaril.Wasm.Wac.TypeOfX.Defs

/-! # Static linking of scalar `wasm-jco new --ref` packages

The local translations use the tool's read-back checks and WAC's package
decoder on the same bytes. Routing observes a single provider and socket with
all imports satisfied. It records which provider export supplies each socket
argument and which socket exports are exposed.
-/

@[expose] public section

namespace Silmaril.Wasm.Link.JcoRef

open Component (Iface)
open Component.Reference (Simple SimpleI SimpleExport)
open JcoTool
open Wac

/-- The checked scalar interface and its actual Core implementation. Export
indices are positions in the module's numeric export list, as in the jco reader. -/
structure Projection where
  package : PkgType
  mod : Module
  imports : Iface
  exports : List SimpleExport

/-- A read-back receipt and a WAC package decoding for the same component bytes. -/
def projects {S : Type} (read : ByteArray → Except String S)
    (project : PkgType → S → Projection) : SetRel ByteArray Projection :=
  {p | ∃ s pkg nom, read p.1 = .ok s ∧ TypeOf.decodeAnyX p.1 = .ok (pkg, nom) ∧
    p.2 = project pkg s}

def providerProjection (pkg : PkgType) (s : Simple) : Projection :=
  ⟨pkg, s.mod.mod, [], s.exports⟩

def socketProjection (pkg : PkgType) (s : SimpleI) : Projection :=
  ⟨pkg, s.mod.mod, s.imports, s.exports⟩

def providerTranslation : SetRel ByteArray Projection :=
  projects RefSimple.readSimple providerProjection

def socketTranslation : SetRel ByteArray Projection :=
  projects RefSimpleI.readSimpleI socketProjection

/-- The package keys used by WAC for a single socket and plug. -/
def plugRegistry (socket provider : PkgType) : PkgEnv :=
  [("plug:socket", socket), ("plug:p0", provider)]

/-- Elaborate a plug document against the package types decoded from the
two component binaries, with the package keys used by `wasm-wac plug`. -/
def componentPlug (doc : Syntax.Document) : SetRel (ByteArray × ByteArray) CGraph :=
  {p | ∃ provider socket pn sn,
    TypeOf.decodeAnyX p.1.1 = .ok (provider, pn) ∧
    TypeOf.decodeAnyX p.1.2 = .ok (socket, sn) ∧
    ((plugRegistry socket provider, doc), p.2) ∈ Relational.Component.link}

def coreLink (ns : String) : SetRel (Projection × Projection) Module :=
  {p | ((p.1.1.mod, p.1.2.mod), p.2) ∈ Relational.Core.link ns}

/-- Edges use the function names at their respective sides of the boundary.
The types and index spaces remain in the two underlying footprints. -/
structure Routing where
  arguments : List (String × String)
  exports : List (String × String)
  deriving DecidableEq

/-- Follow WAC argument aliases back to `plug:p0` and public exports to
`plug:socket`. Allow a renamed public function. -/
def componentRouting (g : CGraph) : Option Routing := do
  let fp := Relational.Component.footprint g
  guard fp.imports.isEmpty
  let some (_, provider) := fp.wiring.find? fun (node, _) =>
      match node.op with
      | .inst "plug:p0" [] [] => true
      | _ => false
    | none
  let some (⟨.inst _ _ args, _⟩, socket) := fp.wiring.find? fun (node, _) =>
      match node.op with
      | .inst "plug:socket" _ _ => true
      | _ => false
    | none
  let aliasOf (source slot : Nat) : Option String := do
    let .alias inst name ← g.opOf? slot | none
    guard (inst == source)
    return name
  let arguments ← args.mapM fun (required, slot) => do
    return (required, ← aliasOf provider slot)
  let exports ← fp.exports.mapM fun (publicName, slot, _) => do
    return (publicName, ← aliasOf socket slot)
  return ⟨arguments, exports⟩

/-- Follow the Core recipe's resolved function indices. Select the original
socket exports from the merged interface, which also contains provider exports. -/
def coreRouting (fp : Relational.Core.Footprint) : Option Routing := do
  guard fp.result.imports.isEmpty
  guard (fp.consumer.imports.length == fp.relocation.imports.length)
  let arguments ← (fp.consumer.imports.zip fp.relocation.imports).mapM fun ((imp, _), target) => do
    guard (imp.moduleName == fp.namespaceName)
    let (exp, _) ← fp.provider.exports.find? fun (e, _) =>
      e.name == imp.name && decide (e.index = .func target)
    return (imp.name, exp.name)
  let exports ← fp.consumer.exports.mapM fun (exp, ty) => do
    let (linked, _) ← fp.result.exports.find? fun (e, t) => e.name == exp.name && decide (t = ty)
    return (exp.name, linked.name)
  return ⟨arguments, exports⟩

/-- Compare the two link outcomes through their actual static wiring. -/
def sameRouting (ns : String) (provider socket : Projection) : SetRel CGraph Module :=
  {p | ∃ (w : GC.Recipe.Assembly ns provider.mod socket.mod p.2)
      (fp : Relational.Core.Footprint) (routing : Routing),
    Relational.Core.footprint w = some fp ∧ componentRouting p.1 = some routing ∧
      coreRouting fp = some routing}

end Silmaril.Wasm.Link.JcoRef
