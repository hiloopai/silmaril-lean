module

public import Silmaril.Calculi.Forth.Typed.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Typing.Defs

/-!
# Finite typed Forth to positional λSSA

The input is at index zero. Stack cells form a right-nested product
ending in unit. Dictionary calls are expanded by the finite fold.
-/

@[expose] public section
namespace Silmaril.Calculi.Forth.ToSSA

open Typed Isotope Isotope.LambdaSSA

variable {A N P T : Type} {S : Spec A P T}

def stackTy : Shape T → Ty T
  | [] => .unit
  | t :: ts => .product (.base t) (stackTy ts)

def pack : List A → Value A
  | [] => .unit
  | a :: xs => .pair (.atom a) (pack xs)

/-- No opcode carries a dictionary, branch, program or stack tail. -/
inductive Op (S : Spec A P T) where
  | lit (a : A)
  | test (t : T) (ok : S.flag t)
  | prim (p : P) (e : Effect T) (ok : S.prim p e)

instance : HasTy (Op S) (Ty T) where
  src
    | .lit _ => .unit
    | .test t _ => .base t
    | .prim _ e _ => stackTy e.input
  trg
    | .lit a => .base (S.lit a)
    | .test .. => .coprod .unit .unit
    | .prim _ e _ => stackTy e.output

/-- Produce (prefix, suffix) from the stack at index zero. After the
inner pair elimination the old head is at index three. -/
def split {Φ : Type} : Nat → Tm Φ
  | 0 => .pair .unit (.var 0)
  | n + 1 => .let₂ (.var 0) (.let₂ (split n) (.pair (.pair (.var 3) (.var 1)) (.var 0)))

/-- Splice the suffix at index k below the prefix at zero. Each
destructuring introduces two variables above that suffix. -/
def join {Φ : Type} : Nat → Nat → Tm Φ
  | 0, k => .var k
  | n + 1, k => .let₂ (.var 0) (.pair (.var 1) (join n (k + 2)))

/-- Only the prefix is passed to the primitive. The suffix remains
bound even when the input or output prefix is empty. -/
def primitive (p : P) (e : Effect T) (ok : S.prim p e) : Tm (Op S) :=
  .let₂ (split e.input.length)
    (.let₁ (.op (.prim p e ok) (.var 1)) (join e.output.length 1))

/-- Eliminate the test result, then rebind the remaining stack at zero
for the chosen arm. True is the left injection. -/
def branch {t : T} (ok : S.flag t) (yes no : Tm (Op S)) : Tm (Op S) :=
  .let₂ (.var 0)
    (.case (.op (.test t ok) (.var 1)) (.let₁ (.var 1) yes) (.let₁ (.var 1) no))

def algebra (S : Spec A P T) : Algebra S (fun _ _ => Tm (Op S)) where
  skip _ := .var 0
  seq := .let₁
  lit a _ := .pair (.op (.lit a) .unit) (.var 0)
  prim p _ _ h := primitive p h.effect h.valid
  branch := branch

def compile {d : Dictionary A N P} {ws : Code A N P} {i o : Shape T}
    (f : Finite S d ws i o) : Tm (Op S) :=
  f.fold (algebra S)

end Silmaril.Calculi.Forth.ToSSA
