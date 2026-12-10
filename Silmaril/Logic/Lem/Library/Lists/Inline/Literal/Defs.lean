module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Import
public import Silmaril.Logic.Lem.Recursion.Spine.Elaborate
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The two recursive bindings needed by Isabelle's reverseAppend inline -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Literal
open Core Recursion.Spine Elaboration
open scoped Shallow

/-- Excerpts of library/list.lem at Lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE. -/
def source := lem_files% ["list.lem" => "
val (++) : forall 'a. list 'a -> list 'a -> list 'a
let rec (++) xs ys = match xs with
  | [] -> ys
  | x :: xs' -> x :: (xs' ++ ys)
end
val reverseAppend : forall 'a. list 'a -> list 'a -> list 'a
let rec reverseAppend l1 l2 = match l1 with
  | [] -> l2
  | x :: xs -> reverseAppend xs (x :: l2)
end
val reverse : forall 'a. list 'a -> list 'a
let reverse l = reverseAppend l []
let inline {isabelle} reverseAppend l1 l2 = ((reverse l1) ++ l2)"]

inductive Op where
  | append | reverse
  deriving DecidableEq

def Op.name : Op → String
  | .append => "++"
  | .reverse => "reverseAppend"

def declarations := (source.val.head (by decide +kernel)).decls

def spec (d : Op) : Surface.Scheme :=
  (declarations.findSome? fun decl => match decl.val with
    | .spec x none sch => if x.val == d.name then some sch else none
    | _ => none).get (by cases d <;> lem_rfl)

def binding (d : Op) : Recursion.Source.Binding :=
  (declarations.findSome? fun decl => match decl.val with
    | .value (.recursive .all [b]) => if Recursion.Source.name b == d.name then some b else none
    | _ => none).get (by cases d <;> lem_rfl)

def initial := World.start {target := .isabelle} TypeModel.unit

/-- Use exactly the shared scoped constructor import. -/
def world := initial.extend Cons.key Cons.scheme (Cons.body initial)

def baseScope := Scope.bind {path := ["List"], visible := .mk [] [] []} "::"

def scope (d : Op) : Scope :=
  let sig := (Shallow.success (signatureIn baseScope.visible 100 (spec d)) (by cases d <;> lem_rfl)).val
  baseScope.specify d.name none sig.val

def origin (d : Op) : Origin world (scope d) (binding d) :=
  (Shallow.success (elaborate world (scope d) 120 (binding d)) (by cases d <;> lem_rfl)).val

abbrev elt : Ty 1 := .param 0
abbrev ty := binary elt
abbrev scheme : Scheme := ⟨1, ty⟩

abbrev Shape := Σ n, Ty n × Ty n

def shape (d : Op) : Shape := ⟨_, (origin d).elt, (origin d).sig.result⟩

theorem shape_eq (d : Op) : shape d = ⟨1, elt, ty⟩ := by
  cases d <;> lem_rfl

def arms (d : Op) : Arms world.frag elt ty :=
  cast (congrArg (fun v : Shape => Arms world.frag v.2.1 v.2.2) (shape_eq d)) (origin d).arms

def expected {α : Type} (d : Op) (xs ys : List α) : List α :=
  match d with
  | .append => xs ++ ys
  | .reverse => xs.reverse ++ ys

def model (d : Op) : @Model world.types (decl ty)
  | _, .fresh, _ => expected d

def body {d : Op} (q : Compiled (arms d)) := q.body world.data world.lists

/-- The two recursive definitions only use the scoped constructor. Move
the second closed body along the first extension, keeping its references. -/
abbrev Binary := Closed world.frag ty

def before (ap ra : Binary) : World :=
  (world.extend ["List", "++"] scheme ap).extend ["List", "reverseAppend"] scheme (ra.map Hom.left)

def names := (baseScope.bind "++").bind "reverseAppend"
abbrev revSig : Signature := ⟨["a"], elt.list.arr elt.list⟩
abbrev binarySig : Signature := ⟨["a"], ty⟩

def rhs (inlineSite : Bool) : Surface.Expr :=
  (declarations.findSome? fun decl => match decl.val with
    | .value (.plain .all b) =>
      if !inlineSite then (bindingRhs b).map Prod.snd else none
    | .value (.inline ts b) =>
      if inlineSite && selected .isabelle ts then (bindingRhs b).map Prod.snd else none
    | _ => none).get (by cases inlineSite <;> lem_rfl)

def rev (ap ra : Binary) :=
  (Shallow.success (Directives.Linker.checkAt
    (fun ps => synth (before ap ra) names.visible ps 120) revSig (rhs false)) (by lem_rfl)).val

def ready (ap ra : Binary) : World :=
  (before ap ra).extend ["List", "reverse"] revSig.scheme (rev ap ra).term

def visible := (names.bind "reverse").visible

def replacement (ap ra : Binary) :=
  (Shallow.success (Directives.Linker.checkAt
    (fun ps => synth (ready ap ra) visible ps 120) binarySig (rhs true)) (by lem_rfl)).val

end Silmaril.Logic.Lem.Library.Lists.Inline.Literal
