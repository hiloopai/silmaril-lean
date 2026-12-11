module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Integer
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # An inferred implementation of the original Word integer reader

The typed functional and parser certificate come from Word.Bodies.
This client uses its preceding imports for the generic spine check.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.BitReader
open Core Elaboration Library Word.Bodies
open scoped Shallow
set_option maxRecDepth 60000

/-- Remove the name of the future definition. There is no pending
specification in the original Word source. -/
def scope : Scope :=
  let ns := visible true
  {path := ns.identity,
   visible := .table ns.identity (ns.values.filter (·.1 != Source.name aux)) ns.modules ns.symbols}

variable {base} (s : Word.Representation.Shapes (Scalar.types base)) (t : Surface.Target)

/-- Check in the same world as the independent Word functional,
with the recursive name in the local environment only. -/
def check :=
  let v := integerSite s t
  lowerWith v.world scope (fun ps => synthWith v.world v.hook scope.visible ps 80) aux

def program := (Shallow.success (check s t) (by lem_rfl)).val
theorem checked : check s t = .ok (program s t) := (Shallow.success _ _).property

theorem inferred : (program s t).1.sig.scheme = ⟨0, auxTy⟩ := by lem_rfl

def body : Elaboration.Body (integerSite s t).world.frag ⟨0, auxTy⟩ :=
  let q := program s t
  let w := (integerSite s t).world
  cast (congrArg (Elaboration.Body w.frag) (inferred s t)) (q.2.body w.data w.lists)

def read : Int → List Bool → Int := (integerSite s t).eval (body s t)

end Silmaril.Logic.Lem.Recursion.Spine.BitReader
