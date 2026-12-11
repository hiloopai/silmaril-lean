module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Install
public import Silmaril.Logic.Lem.Shallow.Defs
public import Silmaril.Logic.Lem.Shallow.Checkpoint.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The same recursive calls with inferred or incomparable signed constraints -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Example
open Core
open scoped Shallow

def unsigned := lem_files% ["casefile.lem" =>
"class (C 'a) val see : 'a -> bool end
let rec first stop x = if stop then see x else second true x
and second stop x = if stop then false else first true x
"]

def signed := lem_files% ["casefile.lem" =>
"class (C 'a) val see : 'a -> bool end
class (D 'a) val other : 'a -> bool end
class (E 'a) val extra : 'a -> bool end
val first : forall 'a. C 'a, D 'a => bool -> 'a -> bool
val second : forall 'a. C 'a, E 'a => bool -> 'a -> bool
let rec first stop x = if stop then see x else second true x
and second stop x = if stop then false else first true x
"]

def file (extras : Bool) : Surface.File := if extras then signed.val[0] else unsigned.val[0]
abbrev ps := ["a"]
abbrev xs := ["first", "second"]
abbrev req (name field : String) : Classes.Requirement 1 :=
  ⟨⟨["Casefile", name], [(field, .arr (.param 0) .bool)], false⟩, 0⟩
abbrev C := req "C" "see"
abbrev D := req "D" "other"
abbrev E := req "E" "extra"
abbrev live := [C]
abbrev order (extras : Bool) (i : Fin 2) : Prefix 1 := ⟨C, if extras then [if i = 0 then D else E] else []⟩
abbrev sig : Signature 1 2 := ⟨fun _ => .bool, fun _ => .arr (.param 0) .bool⟩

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

def layout? (isa : Bool) (f : Surface.File) (name := "Casefile") := Elaboration.layoutWith (plan isa) (target isa)
  (Elaboration.origin f) 64 (Elaboration.fileScope [] (start isa) f name) f.decls

def pair? : Surface.DeclNode → Option (Fin 2 → Source.Binding)
  | .value (.recursive .all [l, r]) => some (fun i => if i = 0 then l else r)
  | _ => none

variable (isa extras : Bool)

def layout := Shallow.success (layout? isa (file extras)) (by cases isa <;> cases extras <;> lem_rfl)
def jobs := (layout isa extras).val.val.2
def prelude := Shallow.success
  (Elaboration.compileWith 64 (start isa) (Classes.Adapter.hooks (cls isa) 64) (jobs isa extras).dropLast)
  (by cases isa <;> cases extras <;> lem_rfl)

def previous := (prelude isa extras).val.1
def scope? := match (jobs isa extras).getLast? with
  | some (.install s ..) => some s
  | _ => none
def scope := (scope? isa extras).get (by cases isa <;> cases extras <;> lem_rfl)
def decl := (file extras).decls.getLast (by cases extras <;> decide +kernel)
def pair := (pair? (decl extras).val).get (by cases extras <;> lem_rfl)
theorem on : (previous isa extras).rules = some (policy isa) := (prelude isa extras).val.2.extension.rules_eq
def info := Classes.Adapter.inventory ((cls isa).readNotes (on isa extras)) (scope isa extras).visible
def checked := rows? (previous isa extras) (scope isa extras) (info isa extras) ps xs sig (pair extras) 64
def rows := (checked isa extras).get (by cases isa <;> cases extras <;> lem_rfl)

theorem collected : (rows isa extras).val.uses 0 = [C] ∧ (rows isa extras).val.uses 1 = [] := by
  constructor <;> cases isa <;> cases extras <;> lem_rfl

def group? := (rows isa extras).val.check? live (order extras) 64
theorem accepts : (group? isa extras).isSome := by cases isa <;> cases extras <;> lem_rfl
def origin := ((group? isa extras).get (accepts isa extras)).val

theorem clauses : (decl extras).val = .value (.recursive .all (List.ofFn (origin isa extras).binding)) := by
  rw [show (origin isa extras).toRows = (rows isa extras).val from ((group? isa extras).get _).property,
    (rows isa extras).property]
  cases extras <;> lem_rfl

abbrev members := worker sig live

variable {T : TypeModel} (δ : TyEnv 1)

def unfoldOnce (f : @Table T _ _ members δ Id) : Table members δ Id :=
  fun z stop x =>
    if z.1 = 0 then (if (show Bool from stop) then z.2.1 x else f ⟨1, z.2⟩ true x)
    else (if (show Bool from stop) then false else f ⟨0, z.2⟩ true x)

def answer : @Table T _ _ members δ Id :=
  fun z stop x =>
    if z.1 = 0 then (if (show Bool from stop) then z.2.1 x else false)
    else (if (show Bool from stop) then false else z.2.1 x)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Example
