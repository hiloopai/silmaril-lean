module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Install
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Flip.File
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Two mutually recursive functions returning polymorphic selectors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick
open Core
open scoped Shallow

def decreasing := lem_files% ["pick.lem" =>
"let apply f x = f x
val first : forall 'a. bool -> 'a -> 'a -> 'a
val second : forall 'a. bool -> 'a -> 'a -> 'a
let rec first b = if b then (fun x _y -> x) else apply second b
and second b = if b then (fun _x y -> y) else apply first true
"]

def cyclic := lem_files% ["pick.lem" =>
"let apply f x = f x
val first : forall 'a. bool -> 'a -> 'a -> 'a
val second : forall 'a. bool -> 'a -> 'a -> 'a
let rec first b = if b then (fun x _y -> x) else apply second b
and second b = if b then (fun _x y -> y) else apply first b
"]

def file : Bool → Surface.File
  | false => decreasing.val[0]'(by decide)
  | true => cyclic.val[0]'(by decide)

abbrev ps := ["a"]
abbrev xs := ["first", "second"]
abbrev sel : Ty 1 := .arr (.param 0) (.arr (.param 0) (.param 0))
abbrev sig : Signature 1 2 := ⟨fun _ => .bool, fun _ => sel⟩
def pub : Elaboration.Publication := {values := xs}

def start (isa : Bool) := Elaboration.World.start (rules (Flip.target isa)) .unit
def before (isa same : Bool) := Elaboration.fileScope [] (start isa) (file same) "Pick"

variable (isa same : Bool)

def layout := Shallow.success
  (Elaboration.layoutWith (fun _ _ d => match d.val with
      | .value (.recursive ..) => some (.ok pub)
      | _ => none) (Flip.target isa) (Elaboration.origin (file same)) 64 (before isa same) (file same).decls)
  (by cases isa <;> cases same <;> lem_rfl)

def findJobs (js : List Elaboration.Job) : Option (Surface.Expr × Elaboration.Scope × Surface.Decl) := do
  let [.definition _ _ _ e, .install s d _] := js | none
  return (e, s, d)

def found := (findJobs (layout isa same).val.val.2).get (by cases isa <;> cases same <;> lem_rfl)
def rhs := (found false false).1
def scope := (found isa same).2.1
def decl := (found false same).2.2

def jobs := [Elaboration.Job.definition ["Pick", "apply"] (before isa same).visible none rhs,
  .install (scope isa same) (decl same) pub]

theorem issued : (layout isa same).val.val.2 = jobs isa same := by cases isa <;> cases same <;> lem_rfl

def pair? : Surface.DeclNode → Option (Fin 2 → Source.Binding)
  | .value (.recursive .all [l, r]) => some (fun i => if i = 0 then l else r)
  | _ => none

def pair := (pair? (decl same).val).get (by cases same <;> lem_rfl)

theorem both : (decl same).val = .value (.recursive .all (List.ofFn (pair same))) := by cases same <;> lem_rfl

def checkedApply := Shallow.success (Elaboration.checkDefinition 32 (start isa) (before isa same).visible rhs none)
  (by cases isa <;> cases same <;> lem_rfl)

def applyTerm : Elaboration.Body (start isa).frag Flip.sig.scheme := Flip.applyTerm (Flip.target isa)
def applyDefs := Elaboration.define (applyTerm isa)
def previous := (start isa).extend ["Pick", "apply"] Flip.sig.scheme (applyTerm isa)

theorem inferred : (⟨(checkedApply isa same).val.sig, (checkedApply isa same).val.body.term⟩ :
    Σ a : Elaboration.Signature, Elaboration.Body (start isa).frag a.scheme) = ⟨Flip.sig, applyTerm isa⟩ := by
  cases isa <;> cases same <;> lem_rfl

def row? (i : Fin 2) :=
  read? (previous isa) (scope isa same) ps xs sig i (pair same i)
    (Elaboration.synth (previous isa) (scope isa same).visible ps 32)

theorem reads : ∀ i : Fin 2, (row? isa same i).isSome := by
  refine Fin.forall_fin_two.mpr ?_; constructor <;> cases isa <;> cases same <;> lem_rfl

def origin : Origin (previous isa) (scope isa same) ps xs sig where
  nonempty := by decide
  params := by decide
  spec := by
    refine Fin.forall_fin_two.mpr ?_
    constructor <;> cases isa <;> cases same <;> exact .signed (by lem_rfl) (by lem_rfl)
  slot := by refine Fin.forall_fin_two.mpr ?_; constructor <;> cases isa <;> cases same <;> lem_rfl
  fresh := by
    refine Fin.forall_fin_two.mpr ?_
    constructor <;> cases isa <;> cases same <;> exact ⟨by lem_rfl, by lem_rfl⟩
  binding := pair same
  row i := (row? isa same i).get (reads isa same i)

/-- Saturated counterpart, independent of the source elaborator.
With "b" as the last argument, the two false inputs form a cycle. -/
def group (F : Fragment) (same : Bool) : Group F sig where
  rules i := .plain (if i = 0 then
    .branch (.var 0) (.ret (.lam (.lam (.var 1)))) (.tail 1 (.var 0))
  else
    .branch (.var 0) (.ret (.lam (.lam (.var 0)))) (.tail 0 (if same then .var 0 else .bool true)))

variable {D : TypeModel} {δ : TyEnv 1}

def rank (z : Key sig δ) : Nat := if (show Bool from z.2) then 0 else if z.1 = 0 then 2 else 1

/-- The flag chooses how to complete both members at false. -/
def picks (last : Bool) : Table sig δ Id := fun z x y =>
  if (show Bool from z.2) then (if z.1 = 0 then x else y) else (if last then y else x)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick
