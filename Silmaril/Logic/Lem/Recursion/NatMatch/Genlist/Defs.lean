module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # List.genlist with the original append and target-specific snoc -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Genlist
open Core
open scoped Shallow
set_option maxRecDepth 40000

/-- Excerpts from library/list.lem at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE. -/
def inputs := lem_files% ["list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val (++) : forall 'a. list 'a -> list 'a -> list 'a (* originally append *)
let rec (++) xs ys = match xs with
                     | [] -> ys
                     | x :: xs' -> x :: (xs' ++ ys)
                   end

declare ascii_rep function (++) = `append`
declare termination_argument append = automatic
declare hol      target_rep function append = infix `++`
declare isabelle target_rep function append = infix `@`
val snoc : forall 'a. 'a -> list 'a -> list 'a
let snoc e l = l ++ [e]

declare hol      target_rep function snoc = `SNOC`
let inline {isabelle;coq} snoc e l = l ++ [e]
val genlist : forall 'a. (nat -> 'a) -> nat -> list 'a


let rec genlist f (n : nat) =
  match (n : nat) with
    | (0:nat) -> []
    | n' + 1 -> snoc (f n') (genlist f n')
  end
declare termination_argument genlist = automatic
declare hol      target_rep function genlist = `GENLIST`
declare isabelle target_rep function genlist = `genlist`"]

def sources : Elaboration.Sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) inputs

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def project (isa : Bool) := inputs.standard (target isa) (by cases isa <;> lem_rfl)
abbrev types (isa : Bool) := (project isa).prepared.types
abbrev world (isa : Bool) := (project isa).development.world
def runtime (isa : Bool) : @Model (types isa) (world isa).frag :=
  (world isa).runtimeAt (project isa).development.files.extension.types_eq

def symbol (isa : Bool) := (Shallow.value? (project isa).development ["List", "genlist"] ⟨1, Kind.generate.type⟩).get
  (by cases isa <;> lem_rfl)

def term (isa : Bool) : Term (world isa).frag Fin.elim0 Kind.generate.type :=
  Indreln.Binders.global (symbol isa).symbol

def value (isa : Bool) (δ : TyEnv 1) : (Nat → (δ 0).carrier) → Nat → List (δ 0).carrier :=
  (symbol isa).apply δ

def expected {α : Type} (mk : Nat → α) (n : Nat) := (List.range n).map mk

end Silmaril.Logic.Lem.Recursion.NatMatch.Genlist
