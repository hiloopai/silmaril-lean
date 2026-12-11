module

public import Silmaril.Calculi.ForspCBPV.Defs

/-! Closed programs used by the source theorems and machine regressions. -/

@[expose] public section
namespace Silmaril.Calculi.ForspCBPV.Examples

open Ident (user)

def church (chooseFirst : Bool) : Term Int64 :=
  let b := Term.lam "x" (.lam "y" (.var (if chooseFirst then "x" else "y")))
  let choose := Term.lam "p" (.lam "t" (.lam "f" (.app (.app (.var "p") (.var "t")) (.var "f"))))
  .app (.app (.app choose b) (.lit 1)) (.lit 2)

def delta : Term Int64 := .lam "x" (.app (.var "x") (.var "x"))

def ignoreOmega : Term Int64 := .app (.lam "unused" (.lit 7)) (.app delta delta)

/-- Rebinding the same source name must preserve the thunk's older capture. -/
def capture : Comp Int64 :=
  .bind (.ret (.lit 12)) (user "force")
    (.bind (.ret (.thunk (.ret (.var (user "force"))))) (user "pop")
      (.bind (.ret (.lit 99)) (user "force") (.force (.var (user "pop")))))

def loop : Comp Int64 := .fix (user "self") (.force (.var (user "self")))

/-- Scott numerals eliminate by choosing a zero or successor thunk.
Successor passes its predecessor as a delayed value. -/
def numeral : Nat → Comp Int64
  | 0 => .lam (user "z") (.lam (user "s") (.force (.var (user "z"))))
  | n + 1 => .lam (user "z") (.lam (user "s") (.app (.force (.var (user "s"))) (.thunk (numeral n))))

/-- Recursive branch of the falling factorial. -/
def succCase : Comp Int64 :=
  .lam (user "p")
    (.bind (.prim "-" (.var (user "n")) (.lit 1)) (user "k")
      (.bind (.app (.app (.force (.var (user "self"))) (.var (user "p"))) (.var (user "k"))) (user "r")
        (.prim "*" (.var (user "n")) (.var (user "r")))))

def casesBody : Comp Int64 :=
  .app (.app (.force (.var (user "count"))) (.thunk (.ret (.lit 1)))) (.thunk succCase)

def factorialBody : Comp Int64 := .lam (user "count") (.lam (user "n") casesBody)

/-- A fixed recursive function applied to two data arguments. -/
def fallingProgram (count : Nat) (start : Int64) : Comp Int64 :=
  .app (.app (.fix (user "self") factorialBody) (.thunk (numeral count))) (.lit start)

def factorial (n : Nat) : Comp Int64 := fallingProgram n (Int64.ofNat n)

/-- Mathematical specification with wrapping arithmetic. -/
def falling : Nat → Int64 → Int64
  | 0, _ => 1
  | n + 1, a => a * falling n (a - 1)

end Silmaril.Calculi.ForspCBPV.Examples
