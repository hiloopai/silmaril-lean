module

import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Symbolic.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Curried constructors in symbolic families -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Symbolic
open Elaboration
open scoped Shallow

private def rows := "type row ''w 'a ''h = vector bool ''w * 'a * vector bool ''h
type box ''m 'a ''n = B of (row ''n 'a ''m) * bool"
private def body := "module A = Nodes include A
let mk x y z : box ''i 'a ''j = A.B (x,y,z) true"
private def signature := "val mk : forall ''i 'a ''j. vector bool ''j -> 'a -> vector bool ''i -> box ''i 'a ''j"
private def read := "
val read : box 1 bool 2 -> bool
let read p = match p with B (x,y,z) b -> y end
assert hit : read (mk [|false;true|] true [|false|])
assert miss : read (mk [|false;true|] false [|false|])"

private def tag := "class (Tag 'a) val tag : 'a -> bool end
instance (Tag bool) let tag x = x end
" ++ rows.replace "vector bool ''w * 'a * vector bool ''h" "vector 'a ''w * bool * vector 'a ''h"
private def qualified := "val mk : forall ''n 'a. Tag 'a; ''n >= 1 => vector 'a ''n -> box ''n 'a ''n
let mk xs = B (xs,tag xs.[0],xs) true"
private def tagged := "
val read : box 2 bool 2 -> bool
let read p = match p with B (x,y,z) b -> y end
assert hit : read (mk [|true;false|])
assert miss : read (mk [|false;true|])"

private def triple := "type t ''n = Item of (bool * bool * bool)"
private def nested := "type t ''n = Item of (bool * (bool * bool))"
private def flatCall := "let mk q : t ''n = Item (true,q,false)"
private def pairCall := "let mk q : t ''n = Item (true,(q,false))"

private def use (lib code : String) : Sources :=
  [("nodes.lem", lib), ("client.lem", "open import Nodes\n" ++ code)]

/-- Shared with the indexed application tests and the pinned differential
driver. The last client lacks a proof that the vector is nonempty. -/
public def cases : List (String × List (String × String) × Bool × Option (List Bool)) :=
  [("symbolicRow", use rows (body ++ read), true, some [true, false]),
   ("rowTyped", use rows (body.replace "let mk" (signature ++ "\nlet mk") ++ read), true, some [true, false]),
   ("rowMismatch", use rows (body.replace "x,y,z" "x,(y,z)"), false, none),
   ("fourFields", use (rows.replace "* vector bool ''h" "* bool * vector bool ''h")
     (body.replace ",z)" ",false,z)"), true, some []),
   ("symbolicFlat", use triple flatCall, true, some []),
   ("symbolicPair", use nested pairCall, true, some []),
   ("badFlat", use nested flatCall, false, none),
   ("badPair", use triple pairCall, false, none),
   ("aliasMismatch", use (triple ++ " type pair = bool * (bool * bool)")
     "let mk (x : pair) : t ''n = Item x", false, none),
   ("opaqueFlat", use (nested ++ " type flat = bool * bool * bool")
     "let mk (x : flat) : t ''n = Item x", false, none),
   ("qualifiedRow", use tag (qualified ++ tagged), true, some [true, false]),
   ("qualifiedPair", use tag (qualified.replace "xs,tag xs.[0],xs" "xs,(tag xs.[0],xs)"), false, none),
   ("qualifiedBound", use tag (qualified.replace "; ''n >= 1" ""), true, none)]

private def good := lem_files% ["sample.lem" =>
  "type t ''n = Item of (bool * bool * bool)
   let mk q : t ''n = Item (true,q,false)"]
private def bad := lem_files% ["sample.lem" =>
  "type t ''n = Item of (bool * bool * bool)
   let mk q : t ''n = Item (true,(q,false))"]

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)
private def linked := good.standard t (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem reachable : ((linked ht).development.world.familyAt ["Sample","mk"]).isSome := by
  rcases ht with rfl | rfl <;> lem_rfl

include ht in
private theorem rejected : (Standard.linkFiles t bad.val).toOption.isNone := by
  rcases ht with rfl | rfl <;> lem_rfl

end Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Symbolic
