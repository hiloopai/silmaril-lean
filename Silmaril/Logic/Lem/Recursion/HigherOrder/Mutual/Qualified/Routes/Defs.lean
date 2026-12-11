module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Install
public import Silmaril.Logic.Lem.Shallow.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Signed mutual calls with independent type and dictionary orders -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes
open Core
open scoped Shallow

def source := lem_files% ["routes.lem" =>
"class (Test 'a)
  val probe : 'a -> bool
end
val left : forall 'a 'b. Test 'a, Test 'b => bool -> 'a -> 'b -> bool
val right : forall 'b 'a. Test 'b, Test 'a => bool -> 'a -> 'b -> bool
let rec left stop x y = if stop then probe x else right true x y
and right stop x y = if stop then probe y else left true x y
"]

def file := source.val[0]'(by decide)
abbrev ps := ["a", "b"]
abbrev xs := ["left", "right"]
abbrev test : Classes.Class := ⟨["Routes","Test"], [("probe", .arr (.param 0) .bool)], false⟩
abbrev p : Prefix 2 := ⟨⟨test, 0⟩, [⟨test, 1⟩]⟩
abbrev sig : Signature 2 2 := ⟨fun _ => .bool, fun _ => .arr (.param 0) (.arr (.param 1) .bool)⟩
abbrev result (i : Fin 2) : Ty 2 := if i = 0 then ctx sig i else .arr .bool (.arr (.param 1) (.arr (.param 0) .bool))

def alignment? (i : Fin 2) := CrossTarget.Order.infer? (p.scheme (result i)) (p.scheme (ctx sig i))

theorem aligned : ∀ i, (alignment? i).isSome := by
  refine Fin.forall_fin_two.mpr ?_; constructor <;> lem_rfl

def orders : Orders sig p := ⟨fun _ => p, result, fun i => (alignment? i).get (aligned i)⟩

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def policy (isa : Bool) := (Classes.Adapter.rules (target isa)).union (rules (target isa)) rfl
def cls (isa : Bool) : Elaboration.Component (Classes.Adapter.rules (target isa)) (policy isa) .unit :=
  Elaboration.Component.left (a := Classes.Adapter.rules (target isa)) (b := rules (target isa)) rfl
def start (isa : Bool) := Elaboration.World.start (policy isa) .unit
def pub : Elaboration.Publication := { values := xs }

def plan (isa : Bool) : Elaboration.Planner := fun t s d =>
  match d.val with
  | .value (.recursive _ bs) => some (.ok {values := bs.map Source.name})
  | _ => (Classes.Adapter.hooks (cls isa) 64).plan t s d

def layout? (isa : Bool) (f : Surface.File) := Elaboration.layoutWith (plan isa) (target isa)
  (Elaboration.origin f) 64 (Elaboration.fileScope [] (start isa) f "Routes") f.decls

def pair? : Surface.DeclNode → Option (Fin 2 → Source.Binding)
  | .value (.recursive .all [l, r]) => some (fun i => if i = 0 then l else r)
  | _ => none

variable (isa : Bool)

def layout := Shallow.success (layout? isa file) (by cases isa <;> lem_rfl)
def jobs := (layout isa).val.val.2
def prelude := Shallow.success
  (Elaboration.compileWith 64 (start isa) (Classes.Adapter.hooks (cls isa) 64) (jobs isa).dropLast)
  (by cases isa <;> lem_rfl)

def previous := (prelude isa).val.1
def scope? := match (jobs isa).getLast? with
  | some (.install s ..) => some s
  | _ => none
def scope := (scope? isa).get (by cases isa <;> lem_rfl)
def decl := file.decls[3]'(by decide)
def pair := (pair? decl.val).get (by lem_rfl)
theorem on : (previous isa).rules = some (policy isa) := (prelude isa).val.2.extension.rules_eq
def info := Classes.Adapter.inventory ((cls isa).readNotes (on isa)) (scope isa).visible
def group? := read? (previous isa) (scope isa) (info isa) ps xs sig p orders pair 64

theorem accepts : (group? isa).isSome := by cases isa <;> lem_rfl
def origin := ((group? isa).get (accepts isa)).val

theorem clauses : decl.val = .value (.recursive .all (List.ofFn (origin isa).binding)) := by
  rw [show (origin isa).binding = pair from ((group? isa).get (accepts isa)).property]
  lem_rfl

abbrev members := shared sig p

variable {T : TypeModel} (δ : TyEnv 2)

/-- Both calls change the stop flag to true. No well-founded order
on dictionary values, or equality between them, is needed. -/
def unfoldOnce (f : @Table T _ _ members δ Id) : Table members δ Id :=
  fun z b stop x y =>
    if z.1 = 0 then (if (show Bool from stop) then z.2.1 x else f ⟨1, z.2⟩ b true x y)
    else (if (show Bool from stop) then b.1 y else f ⟨0, z.2⟩ b true x y)

def answer : @Table T _ _ members δ Id :=
  fun z b stop x y =>
    if z.1 = 0 then (if (show Bool from stop) then z.2.1 x else b.1 y)
    else (if (show Bool from stop) then b.1 y else z.2.1 x)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes
