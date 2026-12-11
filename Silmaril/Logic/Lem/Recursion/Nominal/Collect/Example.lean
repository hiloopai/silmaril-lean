module

public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Input
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The name collector at both selections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect.Example
open Elaboration
open scoped Shallow
set_option maxRecDepth 65000
variable (isa : Bool)
def source := inputs.link (policy isa) (prepared isa).types (adapter (prepared isa)).hooks
  (by cases isa <;> lem_rfl)
abbrev dev := (source isa).development
def part : Component (rules (prepared isa).groups (target isa)) (policy isa) (prepared isa).types :=
  Component.left (a := rules (prepared isa).groups (target isa)) (b := (prepared isa).rules) rfl

def key : Elaboration.Key := ["Caml_typedef", "aux_xs_patternl_of_patternl"]
def linked := (check? (part isa) (dev isa) key).get (by cases isa <;> lem_rfl)

/-- At every constructor this applies the linked operations to the fields
in the written order, including only the first child of P_or. -/
def EquationsAt {v : Elaboration.Frame} {k p} (x : Exports v k p) : Prop :=
  p.Equations (I := v.types) Fin.elim0 x.h x.library.val.ops (v.runtime p.scheme x.fn Fin.elim0)

theorem equations : EquationsAt (linked isa).exports :=
  (linked isa).exports.equations Fin.elim0

end Silmaril.Logic.Lem.Recursion.Nominal.Collect.Example
