module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Read
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The original curried fold at both Standard selections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples
open scoped Shallow
open Reconstruction.Whole
set_option maxRecDepth 8000

/-- The signature and all rows of List.foldl at Lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
def files := lem_files% ["list.lem" => "val foldl : forall 'a 'b. ('a -> 'b -> 'a) -> 'a -> list 'b -> 'a
let rec foldl f b l = match l with
  | [] -> b
  | x :: xs -> foldl f (f b x) xs
end
assert last : foldl (fun x y -> y) false [false;true]"]

abbrev texts {ss} (_ : Shallow.Parsed ss) := ss

def linked (isa : Bool) : Lem.Standard.Linked (if isa then .isabelle else .hol) (texts files) :=
  match isa with
  | false => lem_standard% files .hol
  | true => lem_standard% files .isabelle

def HasTrees (isa : Bool) : Prop :=
  let d := linked isa
  let A := Alignment.ordinary.union (E := all d.prepared.rules.target) (Matches d.prepared.rules.target)
  ∃ x : BatchTree _ d.prepared.rules.target d.source.inputs (Reconstruction.eraseBuild d.development), x.Matches A

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples
