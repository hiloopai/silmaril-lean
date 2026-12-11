module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Linked
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Example
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # All-input equations at a signed mutual declaration with a changing argument -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Example
open Elaboration
open scoped Shallow
set_option maxRecDepth 64000

variable (isa : Bool)
def checked := Mutual.Example.inputs.link _ _ (adapter (Mutual.Example.prepared isa)).hooks
  (by cases isa <;> lem_rfl)

def visit := (site? (checked isa).development ["Check","visit"]).get (by cases isa <;> lem_rfl)

/-- Includes the reverse-declared `free` and both original branches.
No map, library axioms or assumption about a returned value. -/
theorem equations : Nonempty (Solution (visit isa) (Mutual.Example.prepared isa).groups) :=
  linked (visit isa) (.adapter _)

namespace InlineTest

def inputs := lem_files% [
  "flags.lem" => "let inline yes = true let inline no = false",
  "code.lem" => "open import Flags
type tree = Tip of bool | Fork of tree
let rec walk (t:tree) : bool = match t with
| Tip b -> if b then Flags.no else yes
| Fork x -> walk x
end",
  "client.lem" => "open import Code
let observations = [walk (Tip true); walk (Fork (Tip false))]"]

def p := (Shallow.success (Standard.prepare .hol inputs.val) (by lem_rfl)).val
def choose (k : Elaboration.Key) := k == ["Code","walk"]
def checked := inputs.link _ _ (adapterFor p choose).hooks (by lem_rfl)
def site := (site? checked.development ["Code","walk"]).get (by lem_rfl)
theorem valid : Nonempty (Solution site p.groups) := linkedAt site (.adapterFor p choose) rfl

private def expanded? (b : Bool) :=
  let w := checked.development.world
  (Reconstruction.Expression.Read.Inline.reference? (ps := []) (ls := []) (Γ := Fin.elim0) (w := w)
    .hol site.scope.visible ⟨⟨default, "yes"⟩, []⟩ (.bool b)).isSome

example : expanded? true = true := by lem_rfl
example : expanded? false = false := by lem_rfl

end InlineTest
end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Example
