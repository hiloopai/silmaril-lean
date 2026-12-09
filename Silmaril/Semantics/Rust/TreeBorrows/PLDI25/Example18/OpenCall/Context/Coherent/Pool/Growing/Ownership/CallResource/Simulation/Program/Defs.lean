module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs
public import Iris.Algebra.Agree
public import Iris.Instances.IProp

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program

open Iris Iris.BI
open OpenCall (Function callExpr)

abbrev Table := Std.ExtTreeMap String Function compare

def denote (table : Table) : OpenCall.Program := table.get?

abbrev Resource (GF : BundledGFunctors) := ElemG GF (constOF (Agree (DiscreteO Table)))

structure Names where
  target : GName
  source : GName

variable {GF : BundledGFunctors} [Resource GF]
local bi (IProp GF)

/-- Frozen `has_prog`, backed by agreement on the entire finite table. -/
def HasTable (name : GName) (table : Table) : IProp GF :=
  iOwn (F := constOF (Agree (DiscreteO Table))) name (toAgree ⟨table⟩)

instance (name : GName) (table : Table) : Persistent (HasTable (GF := GF) name table) := by
  unfold HasTable
  infer_instance

/-- Frozen `has_fun` ties the lookup to the program's ghost name. -/
def HasFunction (name : GName) (f : String) (fn : Function) : IProp GF :=
  iprop(∃ table : Table, ⌜denote table f = some fn⌝ ∗ HasTable name table)

instance (name : GName) (f : String) (fn : Function) :
    Persistent (HasFunction (GF := GF) name f fn) := by
  unfold HasFunction
  infer_instance

/-- Program resources are independent of the borrow world and of body contracts. -/
abbrev TablesAt (names : Names) (target source : Table) : IProp GF :=
  iprop(HasTable names.target target ∗ HasTable names.source source)

omit [Resource GF] in
/-- Source-indexed program correspondence, with a separately supplied Iris body relation. -/
def RelatedTables (target source : Table) (body : Function → Function → IProp GF) : IProp GF :=
  iprop(□ ∀ f : String, ∀ fnS : Function, ⌜denote source f = some fnS⌝ -∗
    ∃ fnT : Function, ⌜denote target f = some fnT⌝ ∗ body fnT fnS)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program
