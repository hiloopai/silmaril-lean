module

public import Silmaril.Semantics.ModuleTranslation.Defs
public import Silmaril.Wasm.Link.Recipe
public import Silmaril.Wasm.Wac.ElabSpec.Defs

/-! # Relations for static Wasm linking

The Core relation uses the checked binary assembly step of `wasm-merge`.
The component relation uses WAC elaboration in a declared package registry.
The outputs are a Core module and a WAC composition graph respectively.
Execution and store instantiation belong to the respective semantics.
-/

@[expose] public section

namespace Silmaril.Wasm.Link.Relational

namespace Core

open Validation GC
open Silmaril.Semantics.ModuleTranslation (LinkSpec)

/-- In the given provider namespace, relate a provider and consumer to their validated
assembly, with the original recipe as evidence. -/
def link : LinkSpec String Module Module Module := fun ns =>
  {p | Nonempty (Recipe.Assembly ns p.1.1 p.1.2 p.2) ∧ ModuleValid p.2}

/-- Declaration order keeps source import slots and the export index space.
The types here are the closed extern types returned by Core validation. -/
structure Interface where
  imports : List (Import × CExternType)
  exports : List (Export × CExternType)

/-- Pair a module's declarations with its validator-produced types. -/
def interface (m : Module) (ty : CModuleType) : Interface :=
  ⟨m.imports.zip ty.imports, m.exports.zip ty.exports⟩

structure Footprint where
  namespaceName : String
  provider : Interface
  consumer : Interface
  result : Interface
  relocation : Relocation

/-- Project the source and validated merged interfaces with the exact consumer relocation. -/
def footprint {ns : String} {provider consumer result : Module}
    (w : Recipe.Assembly ns provider consumer result) : Option Footprint := do
  let resultType ← validate? result
  return ⟨ns, interface provider w.providerType, interface consumer w.consumerType,
    interface result resultType, Recipe.relocation provider w.imports⟩

end Core

namespace Component

open Wac

/-- WAC elaboration keeps lexical lookup, package resolution, and typed argument selection
in its derivation. An instantiation node in the result describes a declaration. -/
def link : SetRel (PkgEnv × Syntax.Document) CGraph :=
  {p | ElabDoc p.1.1 p.1.2 p.2}

structure Footprint where
  /-- Import name, graph slot, and declared kind. -/
  imports : List (String × Nat × Kind)
  /-- Public name, graph slot, and the kind at that slot. A missing slot stays `none`. -/
  exports : List (String × Nat × Option Kind)
  /-- Instantiation and alias declarations, at their original graph slots. -/
  wiring : List (CNode × Nat)

/-- Project the typed boundary and wiring in the graph's original index space.
Kinds carry the existing interface identities and named type references. -/
def footprint (g : CGraph) : Footprint where
  imports := g.nodes.zipIdx.filterMap fun (nd, i) =>
    (g.importName? i).map fun name => (name, i, nd.kind)
  exports := g.exports.map fun (name, i) => (name, i, g.nodes[i]?.map (·.kind))
  wiring := g.nodes.zipIdx.filter fun (nd, _) =>
    match nd.op with
    | .inst .. | .alias .. => true
    | _ => false

end Component

end Silmaril.Wasm.Link.Relational
