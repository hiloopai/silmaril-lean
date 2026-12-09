module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Iris Lifetime OwnedDerivation

/-- Which of the two related substitutions instantiates the left body.
Under negative polarity the larger substitution is on the left. -/
inductive Polarity where
  | positive
  | negative

def Polarity.flip : Polarity → Polarity
  | .positive => .negative
  | .negative => .positive

def Polarity.left {α : Type} (p : Polarity) (a b : α) : α :=
  match p with
  | .positive => a
  | .negative => b

def Polarity.right {α : Type} (p : Polarity) (a b : α) : α :=
  p.flip.left a b

theorem Polarity.left_flip {α : Type} (p : Polarity) (a b : α) :
    p.flip.left a b = p.right a b := rfl

@[simp] theorem Polarity.right_flip {α : Type} (p : Polarity) (a b : α) :
    p.flip.right a b = p.left a b := by cases p <;> rfl

mutual
  /-- The open premise of the published T-rec rule for data. The only
  hypothesis about the recursive variable is its forward inclusion. -/
  inductive Subtype (L : LocalCtx) (E : ExternalCtx) : Polarity → RecursiveBody → RecursiveBody → Prop where
    | self : Subtype L E .positive .self .self
    | unit {p} : Subtype L E p .unit .unit
    | integer {p} : Subtype L E p .integer .integer
    | boolean {p} : Subtype L E p .boolean .boolean
    | owned {p a b} (n : Nat) : Subtype L E p a b → Subtype L E p (.owned n a) (.owned n b)
    | shared {p a b source target} : LifetimeInclusion L E target source → Subtype L E p a b →
        Subtype L E p (.shared source a) (.shared target b)
    | unique {p a b source target} : LifetimeInclusion L E target source → Subtype L E p a b → Subtype L E p.flip b a →
        Subtype L E p (.unique source a) (.unique target b)
    | product {p fields fields'} : Subtypes L E p fields fields' → Subtype L E p (.product fields) (.product fields')
    | sum {p variants variants'} : Subtypes L E p variants variants' → Subtype L E p (.sum variants) (.sum variants')

  /-- Fields and variants must stay in order and keep their arities. -/
  inductive Subtypes (L : LocalCtx) (E : ExternalCtx) :
      Polarity → List RecursiveBody → List RecursiveBody → Prop where
    | nil {p} : Subtypes L E p [] []
    | cons {p a b rest rest'} : Subtype L E p a b → Subtypes L E p rest rest' → Subtypes L E p (a :: rest) (b :: rest')
end

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
