module

public import Silmaril.Calculi.Forth.Typed.Integer.Thms

/-! # Executable expansion and recursive checking of integer Forth text -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed.Integer.Examples

def empty : Stack spec [] := ⟨[], .nil⟩

def answer (text : String) : Option (List Int) :=
  (expand text).map fun c => (c.denote empty).val

def square := ": square dup * ; 7 6 square"
def choose := ": sign 0 < if -1 else 1 then ; -8 sign 8 sign"

def fact := ": fact dup 0= if drop 1 else dup 1 - recurse * then ; 5 fact"

def unary : Effect Kind := ⟨[.num], [.num]⟩

/-- Address 0 holds fact. Addresses 1 and 2 hold the compiler's two
private branch blocks. The recursive call also carries the old n. -/
def decls : Decls := [(0, unary), (1, unary), (2, unary)]

/-- The compiled dictionary is also small enough to check in the kernel. -/
def factorial : Concrete.Program where
  entries := [
    (0, [.prim (.stack .dup), .prim .zeroEq, .branch 1 2]),
    (1, [.prim (.stack .drop), .lit 1]),
    (2, [.prim (.stack .dup), .lit 1, .prim .sub, .call 0, .prim .mul])]
  main := [.lit 5, .call 0]

def derivation : HasType spec (signatures decls) factorial.main [] [.num] :=
  ((checker.check (signatures decls) factorial.main []).get (by rfl)).2

end Silmaril.Calculi.Forth.Typed.Integer.Examples
