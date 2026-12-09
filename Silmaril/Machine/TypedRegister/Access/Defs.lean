module

public import Silmaril.Machine.TypedRegister.Thms
public import Silmaril.Machine.MemInterface.Supported.Thms

/-!
# Whole-cell register effects

A deterministic model with explicit reads and writes. This provides one client
of signature selection. It has no aliases, special registers or memory effects.
-/

@[expose] public section

namespace Silmaril.Machine.TypedRegister.Access

open MemInterface V2.StepCat

/-- The two operations on a cell with value type `α`. -/
inductive Op (α : Type) where
  | read
  | write (value : α)

def Op.Reply {α : Type} : Op α → Type
  | .read => α
  | .write _ => Unit

variable {I A : Type} (Γ : Context I A) (V : A → Type)

/-- The operand and read reply types depend on the chosen cell. -/
def signature : Interface :=
  ⟨(i : I) × Op (V (Γ.code i)), fun c => c.2.Reply⟩

/-- Reads leave storage untouched. Writes replace just the addressed cell. -/
def model [DecidableEq I] : StepModel (signature Γ V) where
  State := Γ.State V
  step s
    | ⟨i, .read⟩ => (s i, s)
    | ⟨i, .write x⟩ => ((), Function.update s i x)

/-- Static upper bounds on reads and writes, respectively. -/
def within (R W : I → Prop) : (signature Γ V).Cmd → Prop
  | ⟨i, .read⟩ => R i
  | ⟨i, .write _⟩ => W i

/-- A whole-cell request tree whose operations respect the two bounds on every branch. -/
abbrev Program (R W : I → Prop) (α : Type) :=
  V2.Free.FreeI ((signature Γ V).select (within Γ V R W)) α

/-- Execute the supported operations on the ambient register file. -/
def execute [DecidableEq I] {R W : I → Prop} {α : Type} (p : Program Γ V R W α) :
    Γ.State V → α × Γ.State V :=
  Supported.run (model Γ V)
    (Supported.translate ((signature Γ V).inclusion (within Γ V R W)) p)

variable (P : I → Prop)

/-- Either operation is supported if its operand belongs to the selected bank. -/
def inCells (c : (signature Γ V).Cmd) : Prop := P c.1

/-- Reinterpret the witness that the command is supported as a witness that
the cell is declared in the small context. -/
def localize : Interface.Hom ((signature Γ V).select (inCells Γ V P))
    (signature (Γ.select P) V) :=
  ⟨fun c => ⟨⟨c.val.1, c.property⟩, c.val.2⟩, fun _ r => r⟩

/-- Execute supported commands using only the selected cells as state. -/
def localModel [DecidableEq I] : StepModel ((signature Γ V).select (inCells Γ V P)) :=
  restrict (localize Γ V P) (model (Γ.select P) V)

end Silmaril.Machine.TypedRegister.Access
