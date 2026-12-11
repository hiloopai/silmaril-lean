module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Read
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Written
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

/-! # Parsed curried groups with disjoint, overlapping and cyclic equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe
open Core
open scoped Shallow

inductive Case where
  | given | ordered | cycle
  deriving DecidableEq

def given := lem_files% ["clauses.lem" =>
"val f : bool -> bool -> bool
val g : bool -> bool -> bool
let rec f false b = false
and f true b = g false b
and g false b = b
and g true b = f false b
"]

def ordered := lem_files% ["clauses.lem" =>
"val f : bool -> bool -> bool
val g : bool -> bool -> bool
let rec f false b = false
and g b false = b
and f _ b = g b false
and g b _ = f false b
"]

def cycle := lem_files% ["clauses.lem" =>
"val f : bool -> bool -> bool
val g : bool -> bool -> bool
let rec f false b = false
and f true b = g false b
and g false b = f true b
and g true b = f false b
"]

def file : Case → Surface.File
  | .given => given.val[0]'(by decide)
  | .ordered => ordered.val[0]'(by decide)
  | .cycle => cycle.val[0]'(by decide)

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
abbrev xs := ["f","g"]
abbrev sig : Signature 0 2 := ⟨fun _ => .bool, fun _ => .arr .bool .bool⟩
def exports := Exports.shared [] sig
def args : Arguments sig := ⟨fun _ => 1, fun _ _ => .bool, fun _ => .bool, fun _ => rfl⟩
def pub : Elaboration.Publication := {values := xs}

variable (isa : Bool) (c : Case)
def start := Elaboration.World.start (rules (target isa)) .unit
def before := Elaboration.fileScope [] (start isa) (file c) "Clauses"
def layout := Shallow.success
  (Elaboration.layoutWith (fun _ _ d => match d.val with
    | .value (.recursive _ bs) => some (.ok {values := (bs.map Source.name).eraseDups})
    | _ => none) (target isa) (Elaboration.origin (file c)) 32 (before isa c) (file c).decls)
  (by cases isa <;> cases c <;> lem_rfl)

def site? : List Elaboration.Job → Option Elaboration.Scope
  | [.install s ..] => some s
  | _ => none

def scope := (site? (layout isa c).val.val.2).get (by cases isa <;> cases c <;> lem_rfl)
def decl := (file c).decls[2]'(by cases c <;> decide)
def bindings := match (decl c).val with
  | .value (.recursive _ bs) => bs
  | _ => []

theorem shape : (decl c).val = .value (.recursive .all (bindings c)) := by cases c <;> lem_rfl

def jobs := [Elaboration.Job.install (scope isa c) (decl c) pub]
theorem issued : (layout isa c).val.val.2 = jobs isa c := by cases isa <;> cases c <;> lem_rfl

def heads (j : Fin (bindings c).length) : Head ((bindings c).get j) :=
  (head? _).get (by revert j; cases c <;> decide +kernel)

def header : Header (start isa) (scope isa c) (bindings c) [] xs sig exports where
  nonempty := by cases c <;> decide
  params := by decide
  names := by cases c <;> lem_rfl
  spec := by
    intro i; apply Spine.Specification.signed <;> revert i <;> cases isa <;> cases c <;> decide +kernel
  slot := by cases isa <;> cases c <;> decide +kernel
  fresh := fun _ => ⟨rfl, rfl⟩
  args := args
  head := heads c
  arity := by cases c <;> decide +kernel

def lib : Pattern.Linker.Imports (start isa).frame := letI := (start isa).types; ⟨rfl, Hom.right, rfl⟩

def matrix? := ordinary? (header isa c) ((lib isa).resolver (scope isa c).visible [])
  rfl rfl (Elaboration.synth (start isa) (scope isa c).visible [] 16) 8

theorem reads : (matrix? isa c).isSome := by cases isa <;> cases c <;> lem_rfl

def origin : Origin .standard (start isa) (scope isa c) (bindings c) [] xs sig exports where
  header := header isa c
  plain := by simp only [xs, List.forall_mem_cons]; cases isa <;> cases c <;> exact ⟨by lem_rfl, by lem_rfl, by simp⟩
  lib := lib isa
  view := ()
  forms := Reconstruction.Expression.ordinary []
  matrix := (matrix? isa c).get (reads isa c)

/-- One unfolding of each parsed system on arbitrary candidate functions. -/
def next (f g : Bool → Bool → Bool) (i : Fin 2) (x y : Bool) : Bool :=
  if i = 0 then
    if x then (if c = .ordered then g y false else g false y) else false
  else if c = .ordered then (if y then f false x else x)
  else if x then f false y else (if c = .cycle then f true y else y)

def answer (choice : Bool) (i : Fin 2) (x y : Bool) : Bool :=
  if i = 0 then x && (if c = .cycle then choice else y)
  else if c = .ordered then !y && x
  else !x && (if c = .cycle then choice else y)

variable {D : TypeModel}

def candidate (choice : Bool) : Model exports.fragment := fun _ z =>
  z.property ▸ (fun _ => answer c choice z.val)

def demand (F : Fragment) : Group F sig where
  rules := Fin.cases (.plain (.branch (.var 0) (.tail 1 (.bool false)) (.ret (.lam (.bool false)))))
    (fun _ => .plain (.branch (.var 0) (.tail 0 (.bool false)) (.ret (.lam (.var 0)))))

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe
