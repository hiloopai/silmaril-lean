module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Input

/-! # A small mutual group, traversed at its second member -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Example
open scoped Shallow
set_option maxRecDepth 40000

local macro "mutual% " shape:str check:str : term => do
  let [b,l,_] := Traversal.Cmm.inputs.val | Lean.Macro.throwError "expected Bool and List"
  `(lem_files% ["bool.lem" => $(Lean.Syntax.mkStrLit b.source),
    "list.lem" => $(Lean.Syntax.mkStrLit l.source), "syntax.lem" => $shape, "check.lem" => $check])

def inputs := mutual%
"type decl = Decl of expr
and expr = Atom | Op | Block of decl | Apply of expr * expr
 | Many of list expr | Named of list (bool * expr)
let operator (x : expr) : bool = match x with Op -> true | _ -> false end"
"open import Bool List Syntax
let rec value (e:expr) : bool = match e with
 | Atom -> true
 | Op -> true
 | Block d -> false
 | Apply f x -> (Syntax.operator f) && (value x)
 | Many es -> List.all (fun y -> value y) es
 | Named entries -> List.all (fun (k,y) -> value y) entries
end"

end Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Example
