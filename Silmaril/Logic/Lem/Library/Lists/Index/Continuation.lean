module

public import Silmaril.Logic.Lem.Library.Lists.Index.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! # Checking List_extra after the index definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Index
open Core Elaboration Structural Recursion.Spine
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project Index.origin

variable (isa : Bool)

def nextFile := files.val[1]?.get (by lem_rfl)

def exports : Registry :=
  let reg := (project isa).development.exports
  let (s, jobs) := layout isa
  ("List", ⟨s.exports, accessible reg s.requests, jobs.flatMap NameRestriction.introduced⟩) :: reg

abbrev IndexBody (isa : Bool) := Core.Term (world isa).frag Fin.elim0 indexType

variable (b : IndexBody isa)

def start := (world isa).extend ["List", "index"] ⟨1, indexType⟩ b

def publish : Extension (world isa) (start isa b) :=
  Extension.add (world isa) ["List", "index"] ⟨1, indexType⟩ b (by cases isa <;> lem_rfl)

def checkFile := Elaboration.buildWith (Extra.Literal.target isa) (exports isa) (start isa b)
  ((hooks isa).forward (publish isa b)) 1 [nextFile]

def linked := Shallow.success (checkFile isa b) (by cases isa <;> lem_rfl)

def nthRef := (Shallow.value? (linked isa b).val ["List_extra", "nth"] ⟨1, nthType⟩).get
  (by cases isa <;> lem_rfl)

abbrev finalWorld := (linked isa b).val.world

def finalExtension : Extension (world isa) (finalWorld isa b) :=
  (publish isa b).comp (linked isa b).val.files.extension

theorem finalTypes : (finalWorld isa b).types = types isa :=
  (finalExtension isa b).types_eq.trans (project isa).development.files.extension.types_eq

def runFinal : @Model (types isa) (finalWorld isa b).frag :=
  (finalWorld isa b).runtimeAt (finalTypes isa b)

def indexRef := (Shallow.value? (linked isa b).val ["List", "index"] ⟨1, indexType⟩).get
  (by cases isa <;> lem_rfl)

def index (δ : TyEnv 1) : List (δ 0).carrier → Nat → Maybe.Source.Input (types isa) (k := 0) δ :=
  runFinal isa b _ (indexRef isa b).symbol δ

def nth (δ : TyEnv 1) : List (δ 0).carrier → Nat → (δ 0).carrier :=
  runFinal isa b _ (nthRef isa b).symbol δ

end
end Silmaril.Logic.Lem.Library.Lists.Index
