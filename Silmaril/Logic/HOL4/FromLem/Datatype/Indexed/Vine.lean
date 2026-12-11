module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Source
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Example
import all Silmaril.Logic.Lem.Shallow.Standard

@[expose] public section

/-! Re-link the shared Vine client with the HOL selection. Kernel
conversion at the client and the two assertions lets us reuse their
computation proofs without identifying the two link policies. -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Vine

open Lem
open scoped Lem.Shallow
open Lem.ToIsabelle.Variant.Indexed.Example (g Γ root)
set_option maxRecDepth 30000

def original := ToIsabelle.Variant.Indexed.Example.src.standard .hol (by lem_rfl)

theorem linked : Lem.Standard.linkSources .hol _ = .ok original :=
  Shallow.Parsed.standard_ok _ _

attribute [local irreducible] original g ToIsabelle.Variant.Indexed.Example.d

theorem exports : Exported original.development.world g.schema :=
  ((exports? original g.schema).get (by lem_rfl)).down

theorem judgments (V : Family.Supply) (t : Core.Sentence g.schema.labels.fragment) :
    Family.family.holds (Development.runtime original.development.world)
        (Family.sentence V (t.map (link original exports.layout))) ↔
      t.holds ⟨_, operations original exports.layout V⟩ :=
  linked_iff original exports.layout V t

section Client

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)

structure Client where
  arg : Core.Ty 0
  bud : Shallow.Value d.development ["Client", "bud"] ⟨0, .arr .bool arg⟩
  read : Shallow.Value d.development ["Client", "read"] ⟨0, .arr arg .bool⟩
  fallen : Shallow.Value d.development ["Client", "fallen"] ⟨0, arg⟩

def client? : Option (Client d) := do
  let a ← root d.development.world
  return ⟨a, ← Shallow.value? _ _ _, ← Shallow.value? _ _ _, ← Shallow.value? _ _ _⟩

variable {d}

def Client.call (u : Client d) : Core.Term d.development.world.frag Γ .bool :=
  .app (.global ⟨_, u.read.symbol, Fin.elim0⟩) (.app (.global ⟨_, u.bud.symbol, Fin.elim0⟩) (.var 0))

def before := (client? original).get (by lem_rfl)

attribute [local irreducible] before

abbrev Reads (w : Elaboration.World) (t : Core.Term w.frag Γ .bool) :=
  letI := w.types
  ∀ δ ρ, t.eval w.runtime δ ρ = ρ 0

variable (V : Family.Vocabulary 0)

theorem original_equation : Family.family.holds (Development.runtime original.development.world)
    (Basic.comparison V before.call (.var 0)) := by
  apply (Basic.comparison_iff ..).mpr
  lem_show Reads ToIsabelle.Variant.Indexed.Example.world ToIsabelle.Variant.Indexed.Example.lhs
  exact (ToIsabelle.comparison_iff ..).mp ToIsabelle.Variant.Indexed.Example.equation

end Client

def hit := Shallow.namedClaim original.development ["Client", "hit"] (by lem_rfl)
def miss := Shallow.namedClaim original.development ["Client", "miss"] (by lem_rfl)

theorem hit_holds : hit.Holds := by
  lem_show ToIsabelle.Variant.Indexed.Example.hit.Holds
  exact ToIsabelle.Variant.Indexed.Example.hit_holds

theorem miss_false : miss.claim.run = false := by
  lem_show ToIsabelle.Variant.Indexed.Example.miss.claim.run = false
  exact ToIsabelle.Variant.Indexed.Example.miss_false

theorem assertions (V : Family.Supply) :
    Family.family.holds (Development.runtime original.development.world) (Family.claim V hit.claim) ∧
    ¬Family.family.holds (Development.runtime original.development.world) (Family.claim V miss.claim) := by
  rw [Development.runtime, Family.claim_run_iff, Family.claim_run_iff, miss_false]
  exact ⟨hit_holds, Bool.false_ne_true⟩

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Vine
