module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Check
public import Silmaril.Logic.Lem.Recursion.Spine.Elaborate
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Kernel replay of the pinned List.zip declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 40000

/-- Selected declarations from library/list.lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
def inputs := lem_files% ["list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val zip : forall 'a 'b. list 'a -> list 'b -> list ('a * 'b)
let rec zip l1 l2 = match (l1, l2) with
  | (x :: xs, y :: ys) -> (x, y) :: zip xs ys
  | _ -> []
end
declare termination_argument zip = automatic
declare isabelle target_rep function zip = `List.zip`
declare {ocaml;hol} rename function zip = list_combine"]

def declarations := (inputs.val.head (by decide +kernel)).decls

def binding : Source.Binding :=
  (declarations.findSome? fun decl => match decl.val with
    | .value (.recursive .all [b]) => some b
    | _ => none).get (by lem_rfl)

/-- The smaller declaration frame allows the primitive interpretations
to vary independently of the two Standard developments. -/
def initial := World.start {target := .hol} TypeModel.unit
def world := initial.extend Cons.key Cons.scheme (Cons.body initial)
def baseScope := Scope.bind {path := ["List"], visible := .mk [] [] []} "::"

abbrev elt : Ty 2 := .param 0
abbrev other : Ty 2 := .param 1
abbrev type := binary elt other (.list (.prod elt other))

def spec : Surface.Scheme :=
  (declarations.findSome? fun decl => match decl.val with
    | .spec x none ty => if x.val == "zip" then some ty else none
    | _ => none).get (by lem_rfl)

def scope :=
  let sig := (Shallow.success (signatureIn baseScope.visible 100 spec) (by lem_rfl)).val
  baseScope.specify "zip" none sig.val

def checked := (Shallow.success (Ordered.lowerWith world scope (builtin world scope 120) binding) (by lem_rfl)).val

abbrev Shape := Σ ps : List String, Ty ps.length × Ty ps.length
def shape : Shape := ⟨_, checked.plan.elt, checked.plan.sig.result⟩
theorem shape_eq : shape = ⟨["a", "b"], elt, type⟩ := by lem_rfl
def code : Template world.frame scope binding ["a", "b"] elt type :=
  cast (congrArg (fun s : Shape => Template world.frame scope binding s.1 s.2.1 s.2.2) shape_eq) checked.plan.code

def expected {I : TypeModel} : Model (decl type)
  | _, .fresh, _ => List.zip

def compiled : Compiled code.arms := (compile _).get (by lem_rfl)

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def project (isa : Bool) := inputs.standard (target isa) (by cases isa <;> lem_rfl)

def value (isa : Bool) := (Shallow.value? (project isa).development ["List", "zip"] ⟨2, type⟩).get
  (by cases isa <;> lem_rfl)

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip
