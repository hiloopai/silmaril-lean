module

public import Silmaril.Logic.Lem.Core.Library.Defs

/-! # Typed natural-number programs and their runtime interpretations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core

abbrev elt : Ty 1 := .param 0
abbrev op : Ty 1 := .arr elt (.arr elt elt)

abbrev builder : Ty 1 := .arr .nat elt
abbrev combine : Ty 1 := .arr elt (.arr (.list elt) (.list elt))

inductive Kind where
  | repeat | square | generate
  deriving DecidableEq

def Kind.type : Kind → Ty 1
  | .repeat => .arr .nat (.arr elt (.list elt))
  | .generate => .arr builder (.arr .nat (.list elt))
  | .square => .arr op (.arr elt (.arr elt (.arr .nat elt)))

/-- No algebraic laws on `mul`. The test comes from the checked body. -/
def square {α : Type} (test : Nat → Bool) (mul : α → α → α) (a b : α) : Nat → α
  | 0 => a
  | 1 => mul a b
  | j + 2 =>
    let n := j + 2
    square test mul (if test n then a else mul a b) (mul b b) (n / 2)
termination_by n => n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- Structural decrease is independent of the interpretation of the
combining operation. Its order matters for the resulting list. -/
def generate {α : Type} (put : α → List α → List α) (mk : Nat → α) : Nat → List α
  | 0 => []
  | j + 1 => put (mk j) (generate put mk j)

inductive Program (F : Fragment) : Kind → Type where
  | repeat : Program F .repeat
  | generate (put : Term F Fin.elim0 combine) : Program F .generate
  | square (test : Term F (Ctx.push Fin.elim0 (.nat : Ty 1)) .bool) : Program F .square

variable {I : TypeModel} {F : Fragment}

def predicate (M : Model F) (δ : TyEnv 1) (test : Term F (Ctx.push Fin.elim0 (.nat : Ty 1)) .bool) (n : Nat) : Bool :=
  test.eval M δ (Env.push (fun i => i.elim0) (a := .nat) n)

namespace Program

def value (M : Model F) (δ : TyEnv 1) : {k : Kind} → Program F k → Val δ k.type
  | _, .repeat => List.replicate
  | _, .generate put => NatMatch.generate (put.value M δ)
  | _, .square test => NatMatch.square (predicate M δ test)

end Program
end Silmaril.Logic.Lem.Recursion.NatMatch
