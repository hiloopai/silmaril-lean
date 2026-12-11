module

public import Silmaril.Logic.Lem.Classes.Adapter.Permutations.Input
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Recover the actual schemes and symbols in the OCaml Light example -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Permutations
open Core
open Recursion.Spine.Ordered.Qualified.Lists (elt target)
open scoped Shallow
set_option maxRecDepth 60000

def permTy := Ty.arr (.list elt) (.list (.list elt))
def distinctType : Qualified := ⟨⟨1, .arr (.list elt) .bool⟩, [⟨Library.Lists.eqClass, 0⟩]⟩
def testType : Qualified := ⟨⟨1, .arr (.list elt) (.arr (.list elt) .bool)⟩, [⟨Library.Lists.eqClass, 0⟩]⟩

noncomputable section
variable (isa : Bool)

def project := input.standard (target isa) (by cases isa <;> lem_rfl)
def context :=
  let p := project isa
  let notes := p.prepared.classes.readNotes (w := p.development.world) p.development.files.extension.rules_eq
  (inventory notes (Elaboration.publicNames p.development.exports)).context

def distinct := (Shallow.value? (project isa).development ["Caml_typedef", "list_distinct"] distinctType.lower).get
  (by cases isa <;> lem_rfl)
def insert := (Shallow.value? (project isa).development ["Caml_typedef", "insert"] ⟨1, .arr elt permTy⟩).get
  (by cases isa <;> lem_rfl)
def perms := (Shallow.value? (project isa).development ["Caml_typedef", "perms"] ⟨1, permTy⟩).get
  (by cases isa <;> lem_rfl)
def test := (Shallow.value? (project isa).development ["Caml_typedef", "list_perm"] testType.lower).get
  (by cases isa <;> lem_rfl)

end
end Silmaril.Logic.Lem.Classes.Adapter.Permutations
