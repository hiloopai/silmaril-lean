module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Examples
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Four target equations at the linked symbols, including the imported operation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Examples.Client
open Core Elaboration Indreln.Binders
open scoped Shallow
set_option maxRecDepth 60000

variable (isa : Bool)
def inputs := (Shallow.success (Standard.prepare (Examples.target isa) peers.val) (by cases isa <;> lem_rfl)).val
def linked := peers.link _ (inputs isa).types (adapter (inputs isa)).hooks (by cases isa <;> lem_rfl)
abbrev world := (linked isa).development.world

abbrev a : Ty 1 := .param 0
abbrev leftTy := Ty.arr .bool (.arr (.list a) .bool)
abbrev rightTy := Ty.arr (.list a) (.arr .bool .bool)

def left := (Shallow.value? (linked isa).development ["Flip", "left"] ⟨1, leftTy⟩).get (by cases isa <;> lem_rfl)
def right := (Shallow.value? (linked isa).development ["Flip", "right"] ⟨1, rightTy⟩).get (by cases isa <;> lem_rfl)
def turn := (Shallow.value? (linked isa).development ["Flags", "turn"] ⟨0, .arr .bool .bool⟩).get
  (by cases isa <;> lem_rfl)

def result : Arm → Ty 1
  | .nil => .arr .bool .bool
  | .cons => .arr .bool (.arr a (.arr (.list a) .bool))

/-- Independent statements at the public names. The index selects a
function and a constructor. The entire old table remains in scope. -/
def equations {F : Fragment} (L : Hom Lists.fragment F) (l : F.Const ⟨1, leftTy⟩)
    (r : F.Const ⟨1, rightTy⟩) (g : F.Const ⟨0, .arr .bool .bool⟩) (j : Bool × Arm) :
    let U := Term F Fin.elim0 (result j.2)
    U × U :=
  match j with
  | (false, .nil) => (.lam (.app (.app (global l) (.var 0)) ((Lists.nil a).map L)), .lam (.var 0))
  | (true, .nil) => (.lam (.app (.app (global r) ((Lists.nil a).map L)) (.var 0)), .lam (.var 0))
  | (member, .cons) =>
    let Γ := ((one .bool).push a).push (.list a)
    let xs : Term F Γ (.list a) := .app (.app ((Lists.cons a).map L) (.var 1)) (.var 0)
    let t : Term F Γ (.arr .bool .bool) := .global ⟨⟨0, .arr .bool .bool⟩, g, Fin.elim0⟩
    if member then
      (.lam (.lam (.lam (.app (.app (global r) xs) (.var 2)))),
       .lam (.lam (.lam (.app (.app (global l) (.var 2)) (.var 0)))))
    else
      (.lam (.lam (.lam (.app (.app (global l) (.var 2)) xs))),
       .lam (.lam (.lam (.app (.app (global r) (.var 0)) (.app t (.var 2))))))

attribute [local irreducible] linked

def sides := equations (F := (world isa).frag) (world isa).lists (left isa).symbol (right isa).symbol (turn isa).symbol

theorem targets : letI := (world isa).types; ClosedTargets (sides isa) (world isa).runtime := by
  let _ := (world isa).types
  apply (closedTargets_iff _ _).mpr
  rintro ⟨_ | _, _ | _⟩ δ <;> cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Examples.Client
