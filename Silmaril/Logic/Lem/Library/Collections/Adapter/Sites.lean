module

public import Silmaril.Logic.Lem.Library.Collections.Adapter.Printers
import all Init.Data.String.Legacy

/-! # The type required at each pinned printer site -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections
open Core Elaboration

section
local infixr:60 " ⇒ " => Ty.arr
local notation "a" => Ty.param 0
local notation "b" => Ty.param 1
local notation "c" => Ty.param 2
local notation "r" => set (Ty.prod (Ty.param 0) (Ty.param 1))

/-- These signatures guard metadata only. The ordinary linker must
already have installed a definition with this type. -/
def ordinary? (m x : String) : Option Slot :=
  let one := fun ty => some (mkSlot m x 1 [⟨setType, 0⟩] ty)
  let two := fun ty => some (mkSlot m x 2 [⟨setType, 0⟩, ⟨setType, 1⟩] ty)
  let table := fun ty => some (mkSlot m x 2 [⟨mapKeyType, 0⟩] ty)
  let relation := fun ty => some (mkSlot m x 1 [⟨setType, 0⟩, ⟨eqType, 0⟩] ty)
  match m, x with
  | "Set", "any" | "Set", "all" => one ((a ⇒ .bool) ⇒ set a ⇒ .bool)
  | "Set", "NIN" => some (mkSlot m x 1 [⟨setType, 0⟩] (a ⇒ set a ⇒ .bool) (some "notMember"))
  | "Set", "filter" => one ((a ⇒ .bool) ⇒ set a ⇒ set a)
  | "Set", "bigunion" => one (set (set a) ⇒ set a)
  | "Set", "map" => two ((a ⇒ b) ⇒ set a ⇒ set b)
  | "Set", "sigma" => two (set a ⇒ (a ⇒ set b) ⇒ r)
  | "Set", "cross" => two (set a ⇒ set b ⇒ r)
  | "Set_extra", "leastFixedPointUnbounded" => one ((set a ⇒ set a) ⇒ set a ⇒ set a)
  | "Map", "fromList" => table (.list (.prod a b) ⇒ mapTy a b)
  | "Map", "any" | "Map", "all" =>
    some (mkSlot m x 2 [⟨mapKeyType, 0⟩, ⟨eqType, 1⟩] ((a ⇒ b ⇒ .bool) ⇒ mapTy a b ⇒ .bool))
  | "Map", "size" => some (mkSlot m x 2 [⟨mapKeyType, 0⟩, ⟨setType, 0⟩] (mapTy a b ⇒ .nat))
  | "Map_extra", "find" => table (a ⇒ mapTy a b ⇒ b)
  | "Map_extra", "fromSet" => table ((a ⇒ b) ⇒ set a ⇒ mapTy a b)
  | "Relation", "relComp" =>
    some (mkSlot m x 3 [⟨setType, 0⟩, ⟨setType, 1⟩, ⟨setType, 2⟩, ⟨eqType, 0⟩, ⟨eqType, 1⟩]
      (r ⇒ set (.prod b c) ⇒ set (.prod a c)))
  | "Relation", "relRestrict" => relation (rel a ⇒ set a ⇒ rel a)
  | "Relation", "relConverse" => two (r ⇒ set (.prod b a))
  | "Relation", "relDomain" => two (r ⇒ set a)
  | "Relation", "relRange" => two (r ⇒ set b)
  | "Relation", "relApply" =>
    some (mkSlot m x 2 [⟨setType, 0⟩, ⟨setType, 1⟩, ⟨eqType, 0⟩] (r ⇒ set a ⇒ set b))
  | "Relation", "isIrreflexiveOn" => relation (rel a ⇒ set a ⇒ .bool)
  | "Relation", "withoutTransitiveEdges" => relation (rel a ⇒ rel a)
  | "Relation", name =>
    if ["isReflexive", "isIrreflexive", "isSymmetric", "isAntisymmetric", "isTransitive",
        "isTotal", "isWellFounded"].contains name then relation (rel a ⇒ .bool) else none
  | _, _ => none

end

/-- Ordinary printers use the same dictionary projection as imports. -/
abbrev Slot.selected (e : Slot) := project {erased := [setType, mapKeyType]} e.profile

theorem selected_slot (o : Op) : o.slot.selected = o.profile := rfl

def printerSlot? (k : Key) : Option Slot :=
  (catalog.find? (fun o => o.slot.key == k)).map Op.slot <|>
    match k with
    | [m, x] => ordinary? m x
    | _ => none

private theorem update_fields : ("%e |+ (%e, %e)".splitOn "%e").length = 4 := by decide_cbv

/-- Decide the common operand rule without reducing String.splitOn in
the kernel for HOL4's literal update template. All other formats use
the general decision. -/
def checkOperands (arity : Nat) (xs : List Surface.Name) (rhs : Surface.TermRep) :
    Decidable (Directives.operandsOK .function arity xs rhs) :=
  match rhs with
  | .special fmt es =>
    if h : fmt = "%e |+ (%e, %e)" then
      decidable_of_iff (xs.length ≤ arity ∧ (xs.map (·.val)).Nodup ∧ es.length = 3)
        (by simp [Directives.operandsOK, Directives.isTerm, Directives.formatOK, h, update_fields])
    else inferInstance
  | _ => inferInstance

def matchesSite (t : Surface.Target) (s : Scope) (id : Surface.Path) (xs : List Surface.Name)
    (rhs : Surface.TermRep) (e : Slot) (pr : Printer) : Bool :=
  letI := checkOperands (Directives.arity e.profile.plain.body) xs rhs
  [e.owner] == s.path && components id == [e.ascii.getD e.name] &&
    !Directives.Linker.locked t s.visible id e.key &&
    Directives.Linker.formalsOK s.visible (xs.map Directives.variablePattern) &&
    decide (Directives.operandsOK .function (Directives.arity e.profile.plain.body) xs rhs) &&
    pr.accepts (xs.map (·.val)) rhs

end Silmaril.Logic.Lem.Library.Collections
