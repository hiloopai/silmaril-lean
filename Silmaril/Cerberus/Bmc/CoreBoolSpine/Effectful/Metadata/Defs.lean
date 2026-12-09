module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Defs
public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.CheckedMetadata

open Core CoreAdapter Preexec PreexecCat CoreActionMetadata

/-- Stable syntactic IDs: the true arm uses 0, the false arm 1. A pure arm
emits no row and does not renumber its sibling. -/
def armIds (root : Path) : Ids := fun p =>
  if p = child root 0 then some 0 else if p = child root 1 then some 1 else none

structure Result (M : MemoryModel) (a : Type) where
  plan : Plan M a
  generated : Generated (Fin plan.keys.length → Bool)

/-- Derive IDs, labels, polarities and event forms from admitted syntax.
The existing static classifier checks the literal type/symbolic pointer
shapes as well as the load/store/fence constructor. -/
def generate {M : MemoryModel} {a : Type} (allowed : List Sym) (n : Nat)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) : Option (Result M a) := do
  let shape ← view n [] e
  let rows ← collect (armIds shape.path) (occurrences [] e)
  let ⟨plan, p⟩ ← lower allowed n (fun path _ => Entries.leafAt rows path) e deps
  if h : rows.map (Entry.signature ∘ Prod.snd) = (allActions p).map (fun x => (x.id, x.polarity)) then
    some ⟨plan, ⟨p, rows, h⟩⟩
  else none

/-- The fragment has one ordinary thread and no initializer or fork. Locations
and value facts are still supplied, rather than guessed from operand syntax. -/
def Result.metadata {M : MemoryModel} {a : Type} (r : Result M a)
    (sameLoc : Cat.Matrix (ids r.generated.preexec).length)
    (value : BaseWitness.ValueFacts (ids r.generated.preexec).length) : PreexecSmt.Metadata r.generated.preexec :=
  ⟨fun v => ⟨.ordinary 0, (r.generated.entry v).form⟩, sameLoc, value⟩

def Result.script {M : MemoryModel} {a : Type} (r : Result M a)
    (sameLoc : Cat.Matrix (ids r.generated.preexec).length)
    (value : BaseWitness.ValueFacts (ids r.generated.preexec).length) : Silmaril.Logic.Smt.Script :=
  Effectful.script ⟨r.plan, r.generated.preexec⟩ (r.metadata sameLoc value)

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.CheckedMetadata
