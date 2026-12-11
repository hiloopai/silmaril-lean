module

public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Linked
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Library.Lists.Mapping.Tests

/-! # Recovered OCaml Light constructor equations

Scott Owens, `examples/ocaml_light/caml_typedef.lem` at Lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd, lines 136–147 and 323–336.
See NOTICES/Lem/LICENSE. The surrounding type declarations and imports
are reduced. The standalone replay uses the original imports and prefix.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect.Example
open Elaboration
open scoped Shallow
set_option maxRecDepth 65000

local macro "fixture% " visitor:str : term => do
  let num := Library.Lists.Mapping.Tests.numbers
  let lib := "open import Num\n" ++ Library.Lists.Mapping.Tests.source
  `(lem_files% ["num.lem" => $(Lean.Syntax.mkStrLit num),
    "list.lem" => $(Lean.Syntax.mkStrLit lib), "caml_typedef.lem" => $visitor])

def inputs := fixture% "open import List
type value_name = VN_id of bool
type constantl = bool
type typexpr = bool
type constr = bool
type fieldl = bool
type patternl =
 | P_var of value_name
 | P_any
 | P_constant of constantl
 | P_alias of patternl * value_name
 | P_typed of patternl * typexpr
 | P_or of patternl * patternl
 | P_construct of constr * list patternl
 | P_construct_any of constr
 | P_tuple of list patternl
 | P_record of list (fieldl * patternl)
 | P_cons of patternl * patternl
let rec aux_xs_patternl_of_patternl (pat5:patternl) : list value_name =
  match pat5 with
   | (P_var value_name) -> [value_name]
   | P_any -> []
   | (P_constant constantl) -> []
   | (P_alias patternl value_name) -> (aux_xs_patternl_of_patternl patternl) ++ [value_name]
   | (P_typed patternl typexpr) -> (aux_xs_patternl_of_patternl patternl)
   | (P_or patternl1 patternl2) -> (aux_xs_patternl_of_patternl patternl1)
   | (P_construct constr (patternl_list)) ->  (List.concat (List.map aux_xs_patternl_of_patternl (patternl_list)))
   | (P_construct_any constr) -> []
   | (P_tuple (patternl_list)) ->  (List.concat (List.map aux_xs_patternl_of_patternl (patternl_list)))
   | (P_record (fieldl_patternl_list)) ->  (List.concat (List.map aux_xs_patternl_of_patternl ((List.map (fun (fieldl_,patternl_) -> patternl_) fieldl_patternl_list))))
   | (P_cons patternl1 patternl2) -> (aux_xs_patternl_of_patternl patternl1) ++ (aux_xs_patternl_of_patternl patternl2)
  end"

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

variable (isa : Bool)
def prepared := (Shallow.success (Standard.prepare (target isa) inputs.val) (by cases isa <;> lem_rfl)).val
abbrev policy := (rules (prepared isa).groups (target isa)).union (prepared isa).rules rfl
end Silmaril.Logic.Lem.Recursion.Nominal.Collect.Example
