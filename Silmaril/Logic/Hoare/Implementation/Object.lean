module

public import Silmaril.Logic.Hoare.Implementation.Thms

/-! # A small register machine with individually selectable functions

This example defines its own instructions and function table.
It has no file format, architecture, loader or external dependencies.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Implementation.Example

open Typed Fragment

inductive Op
  | add (n : Nat)
  | clearSaved
  | loop
  | ret

abbrev Body := List Op
abbrev Image := List Body
abbrev Single := {img : Image // img.length = 1}

/-- An unchecked ordinal and the entire function table. -/
structure Selected where
  index : Nat
  image : Image

abbrev Registers := Nat × Nat
abbrev State := Registers × List Nat

/-- The first register is the argument and result. A fall off the end
faults. A jump to itself makes no progress. -/
def run : Body → Registers → Behavior Registers
  | [], _ => .trap
  | .add n :: rest, x => run rest (x.1 + n, x.2)
  | .clearSaved :: rest, x => run rest (x.1, 0)
  | .loop :: _, _ => .spin
  | .ret :: _, x => .done x

def body (f : Single) : Body := f.val[0]'(by rw [f.property]; decide)

def Selects (f : Single) (g : Selected) : Prop :=
  g.image[g.index]? = some (body f)

def spec : Execution (Program.plain Nat) :=
  Execution.plain (fun (n x : Nat) => .done (x + n))

def objects : Execution (Program.plain Single) :=
  Execution.plain (fun f => run (body f))

def images : Execution (Program.plain Selected) :=
  Execution.plain fun (g : Selected) (x : State) =>
    match g.image[g.index]? with
    | none => .trap
    | some code => carry (run code) x

def add (n : Nat) : Single := ⟨[[.add n, .ret]], rfl⟩

/-- Install at a nonzero slot, with a looping neighbor. -/
def install (f : Single) : Selected := ⟨1, [[.loop], body f]⟩

def regs := saved Nat Nat Nat
def memory := saved Registers Registers (List Nat)

theorem selected_sim {f : Single} {g : Selected} (e : Selects f g) :
    Simulation memory (objects.run f) (images.run g) := by
  unfold Selects at e
  simp only [images, Execution.run, Execution.plain, e]
  exact sim_carry (run (body f))

theorem add_sim (n : Nat) : Simulation regs (spec.run n) (objects.run (add n)) := by
  have e : objects.run (add n) = carry (F := Nat) (spec.run n) :=
    funext fun x => (Behavior.done_bind (x.1 + n) (fun z => .done (z, x.2))).symm
  rw [e]; exact sim_carry (spec.run n)

theorem spec_total (n : Nat) :
    Plain.TotalCorrectness spec.logic Set.univ n (fun (x y : Nat) => y = x + n) :=
  Execution.total_iff.mpr fun _ _ => (Behavior.all_done ..).mpr rfl

def contract (n : Nat) (x y : State) : Prop :=
  y.1.1 = x.1.1 + n ∧ y.1.2 = x.1.2 ∧ y.2 = x.2

def spins : Single := ⟨[[.loop]], rfl⟩

def clobber : Single := ⟨[[.clearSaved, .ret]], rfl⟩

end Silmaril.Logic.Hoare.Implementation.Example
