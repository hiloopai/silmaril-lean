module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Arguments
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Supplied
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Two ordinary recursive bodies using the same polymorphic consumer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay
open Core
open scoped Shallow

def carry := lem_files% ["probe.lem" =>
"let relay f y = f y
val carry : forall 'a. 'a -> bool -> 'a
let rec carry x b = if b then x else relay (carry x) true
"]

def guardbit := lem_files% ["probe.lem" =>
"let relay f y = f y
val guardbit : bool -> bool
let rec guardbit b =
  if b then false else if relay guardbit true then relay guardbit b else false
"]

inductive Example | carry | guardbit

def file : Example → Surface.File
  | .carry => carry.val[0]'(by decide)
  | .guardbit => guardbit.val[0]'(by decide)

def name : Example → String
  | .carry => "carry"
  | .guardbit => "guardbit"

abbrev ps : Example → List String
  | .carry => ["a"]
  | .guardbit => []

abbrev sig : (e : Example) → Signature (ps e).length 1
  | .carry => ⟨fun _ => .param 0, fun _ => .arr .bool (.param 0)⟩
  | .guardbit => ⟨fun _ => .bool, fun _ => .bool⟩

def start (isa : Bool) := Elaboration.World.start (Supplied.rules (Flip.target isa)) .unit
def pub (e : Example) : Elaboration.Publication := {values := [name e]}

variable (isa : Bool) (e : Example)

def before := Elaboration.fileScope [] (start isa) (file e) "Probe"

def layout := Shallow.success
  (Elaboration.layoutWith (fun _ _ d => match d.val with
      | .value (.recursive ..) => some (.ok (pub e))
      | _ => none) (Flip.target isa) (Elaboration.origin (file e)) 64 (before isa e) (file e).decls)
  (by cases isa <;> cases e <;> lem_rfl)

def found := (Pick.findJobs (layout isa e).val.val.2).get (by cases isa <;> cases e <;> lem_rfl)
def rhs := (found false .carry).1
def scope := (found isa e).2.1
def decl := (found false e).2.2

def jobs := [Elaboration.Job.definition ["Probe", "relay"] (before isa e).visible none rhs,
  .install (scope isa e) (decl e) (pub e)]

theorem issued : (layout isa e).val.val.2 = jobs isa e := by cases isa <;> cases e <;> lem_rfl

def only? : Surface.DeclNode → Option Source.Binding
  | .value (.recursive .all [b]) => some b
  | _ => none

def binding := (only? (decl e).val).get (by cases e <;> lem_rfl)
theorem only : (decl e).val = .value (.recursive .all [binding e]) := by cases e <;> lem_rfl

def checked := Shallow.success (Elaboration.checkDefinition 32 (start isa) (before isa e).visible rhs none)
  (by cases isa <;> cases e <;> lem_rfl)

def relay : Elaboration.Body (start isa).frag Flip.sig.scheme := Flip.applyTerm (Flip.target isa)
def defs := Elaboration.define (relay isa)
def previous := (start isa).extend ["Probe", "relay"] Flip.sig.scheme (relay isa)

theorem inferred : (⟨(checked isa e).val.sig, (checked isa e).val.body.term⟩ :
    Σ a : Elaboration.Signature, Elaboration.Body (start isa).frag a.scheme) = ⟨Flip.sig, relay isa⟩ := by
  cases isa <;> cases e <;> lem_rfl

def row? (i : Fin 1) := read? (previous isa) (scope isa e) (ps e) [name e] (sig e) i (binding e)
  (Elaboration.synth (previous isa) (scope isa e).visible (ps e) 32)

def origin : Origin (previous isa) (scope isa e) (ps e) [name e] (sig e) where
  nonempty := List.cons_ne_nil _ _
  params := by cases e <;> decide
  spec i := by rw [Fin.eq_zero i]; cases isa <;> cases e <;> exact .signed (by lem_rfl) (by lem_rfl)
  slot i := by rw [Fin.eq_zero i]; cases isa <;> cases e <;> lem_rfl
  fresh i := by rw [Fin.eq_zero i]; cases isa <;> cases e <;> exact ⟨by lem_rfl, by lem_rfl⟩
  binding _ := binding e
  row i := (row? isa e i).get (by rw [Fin.eq_zero i]; cases isa <;> cases e <;> lem_rfl)

variable {D : TypeModel}

def carries (δ : TyEnv 1) (f : Table (sig .carry) δ Id) : Table (sig .carry) δ Id := fun p b =>
  if (show Bool from b) then p.2 else f p true

abbrev args : Arguments (sig .carry) := ⟨fun _ => 1, fun _ _ => .bool, fun _ => .param 0, fun _ => rfl⟩

def rank {δ : TyEnv 1} (p : args.Input (D := D) δ) : Nat := if (show Bool from p.2 (0 : Fin 1)) then 0 else 1

def group (F : Fragment) : Group F (sig .guardbit) where
  rules _ := .plain (.branch (.var 0) (.ret (.bool false))
    (.call 0 (.bool true) (.branch (.var 0) (.tail 0 (.var 1)) (.ret (.bool false)))))

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay
