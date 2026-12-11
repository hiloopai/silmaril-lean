module

public import Silmaril.Logic.Lem.Library.Lists.Defs
public import Silmaril.Logic.Lem.Library.Lists.Fold.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Elaborate
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Kernel replay of the two unguarded fold bindings from List -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Fold.Literal
open Core Recursion.Spine Elaboration
open scoped Shallow

/-- Declarations from library/list.lem at Lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
Includes the two prover representations of each unguarded binding.
See NOTICES/Lem/LICENSE. -/
def source := lem_files% ["list.lem" => "
val foldl : forall 'a 'b. ('a -> 'b -> 'a) -> 'a -> list 'b -> 'a
let rec foldl f b l = match l with
  | []      -> b
  | x :: xs -> foldl f (f b x) xs
end
declare hol      target_rep function foldl = `FOLDL`
declare isabelle target_rep function foldl = `List.foldl`
val foldr : forall 'a 'b. ('a -> 'b -> 'b) -> 'b -> list 'a -> 'b
let rec foldr f b l = match l with
  | []      -> b
  | x :: xs -> f x (foldr f b xs)
end
declare hol      target_rep function foldr = `FOLDR`
declare isabelle target_rep function foldr f b l = `List.foldr` f l b"]

def name : Fold → String
  | .right => "foldr"
  | .left => "foldl"

def declarations := (source.val.head (by decide +kernel)).decls

def spec (d : Fold) : Surface.Scheme :=
  (declarations.findSome? fun decl => match decl.val with
    | .spec x none sch => if x.val == name d then some sch else none
    | _ => none).get (by cases d <;> lem_rfl)

def binding (d : Fold) : Recursion.Source.Binding :=
  (declarations.findSome? fun decl => match decl.val with
    | .value (.recursive .all [b]) => if Recursion.Source.name b == name d then some b else none
    | _ => none).get (by cases d <;> lem_rfl)

def world := World.start {target := .hol} TypeModel.unit

def scope (d : Fold) : Scope :=
  let sig := (Shallow.success (signatureIn (.mk [] [] []) 100 (spec d)) (by cases d <;> lem_rfl)).val
  Scope.specify {path := ["List"], visible := .mk [] [] []} (name d) none sig.val

def origin (d : Fold) : Origin world (scope d) (binding d) :=
  (Shallow.success (elaborate world (scope d) 120 (binding d)) (by cases d <;> lem_rfl)).val

def element : Fold → Ty 2
  | .right => .param 0
  | .left => .param 1

def result : Fold → Ty 2
  | .right => .param 1
  | .left => .param 0

abbrev schemeTy (d : Fold) := d.ty (element d) (result d)

abbrev Shape := Σ n, Ty n × Ty n

def shape (d : Fold) : Shape := ⟨_, (origin d).elt, (origin d).sig.result⟩

theorem shape_eq (d : Fold) : shape d = ⟨2, element d, schemeTy d⟩ := by
  cases d <;> lem_rfl

/-- Only the verified type indices of the elaborated arms change. -/
def arms (d : Fold) : Arms world.frag (element d) (schemeTy d) :=
  cast (congrArg (fun v : Shape => Arms world.frag v.2.1 v.2.2) (shape_eq d)) (origin d).arms

def key (d : Fold) : Key := ["List", name d]

def site (d : Fold) (t : Surface.Target) : Option Surface.Decl :=
  declarations.find? fun decl => match decl.val with
    | .directive (.termRep dst .function id ..) => t == dst && components id == [name d]
    | _ => false

def installed (d : Fold) (q : Compiled (arms d)) : World :=
  world.extend (key d) ⟨2, schemeTy d⟩ (q.body world.data world.lists)

end Silmaril.Logic.Lem.Library.Lists.Fold.Literal
