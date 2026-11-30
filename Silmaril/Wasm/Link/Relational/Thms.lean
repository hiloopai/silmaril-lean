module

public import Silmaril.Wasm.Link.Relational.Defs
public import Silmaril.Wasm.Binaryen.MergeChecked
public import Silmaril.Wasm.Wac.ElabComplete.Thms
public import Silmaril.Wasm.Wac.ElabTyped.Thms
import Silmaril.Proofs.Wasm.Link.Relational.Core

@[expose] public section

namespace Silmaril.Wasm.Link.Relational

namespace Core

open Validation GC

/-- The relational witnesses characterize successful validated binary assembly. -/
theorem link_iff {ns : String} {provider consumer result : Module} :
    ((provider, consumer), result) ∈ link ns ↔ link? ns provider consumer = some result :=
  Silmaril.Proofs.Wasm.Link.Relational.Core.link_iff

/-- A checked two-module `wasm-merge` gives an assembly at the original provider namespace,
using the same resolved indices as the internally retargeted step. -/
theorem checkedMerge_pair_sound {ns consumerNamespace : String} {provider consumer result : Module}
    (h : Binaryen.checkedMerge? [(ns, provider),
      (consumerNamespace, consumer)] = some result) : ((provider, consumer), result) ∈ link ns :=
  Silmaril.Proofs.Wasm.Link.Relational.Core.checkedMerge_pair_sound h

/-- Every relational link admits the typed footprint from its actual assembly and output
validation. The assembly also carries `import_lookup` and the source rewrite equations. -/
theorem link_footprint {ns : String} {provider consumer result : Module} (h : ((provider, consumer), result) ∈ link ns) :
    ∃ w : Recipe.Assembly ns provider consumer result, (footprint w).isSome := by
  obtain ⟨⟨w⟩, resultType, valid⟩ := h
  exact ⟨w, by simp [footprint, validate?_complete valid]⟩

end Core

namespace Component

open Wac

/-- WAC's existing soundness and completeness at the declared-registry boundary. -/
theorem link_iff {packages : PkgEnv} {document : Syntax.Document} {result : CGraph} :
    ((packages, document), result) ∈ link ↔ elabDoc packages document = .ok result :=
  elabDoc_iff.symm

/-- In a WIT-shaped registry, every instantiation has all of its arguments, and the
provider slots in the footprint use the subtyping judgement of the composition model. -/
theorem link_typed {packages : PkgEnv} {document : Syntax.Document} {result : CGraph} (env : EnvWit packages)
    (h : ((packages, document), result) ∈ link) : result.Complete ∧ result.Typed :=
  ElabDoc.typed env h

/-- A binding in the projected wiring refers to a provider at the required WAC subtype. -/
theorem argument_type {packages : PkgEnv} {document : Syntax.Document} {result : CGraph} (env : EnvWit packages)
    (h : ((packages, document), result) ∈ link) {node : CNode} {slot : Nat}
    (listed : (node, slot) ∈ (footprint result).wiring)
    {pkg name : String} {imports : Externs} {args : List (String × Nat)} {provider : Nat}
    (inst : node.op = .inst pkg imports args) (arg : (name, provider) ∈ args) :
    ∃ required, imports.find name = some required ∧ Sub (result.kindOf provider) required :=
  (link_typed env h).2 node (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp listed).1)
    pkg imports args inst (name, provider) arg

end Component

end Silmaril.Wasm.Link.Relational
