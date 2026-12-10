module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Pattern source files accepted by the standard linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Examples

open Core Elaboration

def run (ss : Sources) (t := Surface.Target.hol) : Check (List (Key × Bool)) :=
  (linkSourcesWith (rules t .unit) .unit (adapter t .unit).hooks ss).map fun d =>
    d.development.claims.map fun c => (c.key, c.run)

def flipped : Sources := [("a.lem", "assert p : match false with true -> false | false -> true end")]

def library := ("base.lem", "let id x = x
  val first : forall 'a. 'a -> list 'a -> 'a
  let first fallback xs =
    match id xs with [] -> fallback | h :: _ -> id h end")

def client := ("use.lem", "import Base module B = Base
  val choose : (bool * list bool) -> bool
  let choose (x, xs) =
    let (b, ys) = (B.id x, xs) in B.first b ys
  val both : bool -> bool -> bool
  let both b = function true -> b | false -> false end
  assert empty : choose (true, [])
  assert first : both true (choose (false, [true; false]))
  assert last : choose (true, [false; true])")

end Silmaril.Logic.Lem.Pattern.Linker.Examples
