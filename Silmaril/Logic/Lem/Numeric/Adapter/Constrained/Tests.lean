module

import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Import
meta import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Import
import Silmaril.Logic.Lem.Pattern.Linker.Defs
meta import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Class-constrained vectors in linked Lem files -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Tests
open Elaboration (Check Sources linkSourcesWith linkAfter parseSources Claim)
private abbrev D := Vector.types Core.TypeModel.unit

private def checker (t : Surface.Target) := (adapter t .unit).combine (Pattern.Linker.adapter t D) rfl

private def run (t : Surface.Target) (base : Sources) (src : String) : Check (List Bool) :=
  let hooks := (checker t).hooks
  (linkSourcesWith _ D hooks base).bind fun lib => do
    let client ← parseSources [("client.lem", src)]
    (linkAfter hooks lib.development client).map fun dev => dev.claims.map Claim.run

-- From the pinned library/bool.lem and library/basic_classes.lem.
private def bools := "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
val (<->) [`equiv`] : bool -> bool -> bool
let (<->) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | (false, false) -> true
  | _ -> false
end"

private def eq := "class ( Eq 'a )
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end"

private def boolEq := "instance (Eq bool)
  let (=) = equiv
  let (<>) x y = not (equiv x y)
end"

private def lib : Sources :=
  [("basic_classes.lem", "open import Bool\n" ++ eq ++ "\n" ++ boolEq), ("bool.lem", bools)]

private def same := "open import Basic_classes
val same [`firstEq`] : forall 'a ''n. Eq 'a; ''n >= 1 => vector 'a ''n -> 'a -> bool
let same v x = v.[0] = x
assert equal : same [|true;false|] true
assert different : firstEq [|true;false|] false"

/-- Comparison after specializing a product width and taking a whole row. -/
public def rowEq := "open import Basic_classes
val rowEq : forall 'a ''s ''w ''i. Eq 'a; ''w >= ''i + 1, ''s >= 1 =>
  vector 'a (''w * ''s) -> vector bool ''s -> vector bool ''i -> 'a -> bool
let rowEq xs stride row x = let part = xs.[''i * ''s .. (''i + 1) * ''s] in part.[0] = x
assert second : rowEq [|false;false;true;false|] [|true;true|] [|true|] true
assert first : rowEq [|false;false;true;false|] [|true;true|] ([||] : vector bool 0) true"

private def vectorCases := same ++ "
val opposite : forall ''w 'b. Eq 'b; ''w >= 2 => vector 'b ''w -> bool
let opposite v = if firstEq (v.[1 .. 2]) v.[0] then false else isInequal v.[1] v.[0]
assert swap : opposite [|false;true;true|]
assert neither : opposite [|true;true|]

val fixed : forall 'a. Eq 'a => vector 'a 2 -> bool
let fixed v = firstEq v v.[1]
assert f : fixed [|true;false|]

val concrete : forall ''w. ''w >= 2 => vector bool ''w -> bool
let concrete v = if Basic_classes.isEqual v.[1] false then opposite v else false
assert g : concrete [|true;false|]
let agrees x y = x = y
val front : forall 'a ''w. Eq 'a; ''w >= 1 => vector 'a ''w -> 'a -> bool
let front v x = agrees v.[0] x
assert h : front [|false|] false"

-- L and R have the same carrier. The declared order is R then L,
-- and the two different implementations make a swap observable.
private def twins := "class (L 'a) val left : 'a -> bool end
class (R 'a) val right : 'a -> bool end
instance (L bool) let left b = b end
instance (R bool) let right b = false end
val both : forall 'x ''n. R 'x, L 'x; ''n >= 1 => vector 'x ''n -> bool
let both v = let a = v.[0] in if left a then right a else true
assert fst : both [|true|]
assert snd : both [|false|]"

private def precedence := "class (Check 'a) val accepts : 'a -> bool end
default_instance forall 'a. (Check 'a) let accepts x = false end
val test : forall 'a ''n. Check 'a; ''n >= 1 => vector 'a ''n -> bool
let test v = accepts v.[0]
let before = test [|true|]
instance (Check bool) let accepts b = b end
assert old : before
assert new : test [|true|]
val whole : forall ''n. vector bool ''n -> bool
let whole v = accepts v
assert narrow : whole [|true|]
assert wide : whole [|false;true|]
assert empty : whole ([||] : vector bool 0)"

-- Different classes with the same unqualified name. The specification
-- fixes A.C before B is opened. A shadowing local wins over both methods.
private def shadow := "
module A = struct
  class (C 'a) val test : 'a -> bool end
  instance (C bool) let test x = x end
end
module B = struct
  class (C 'a) val test : 'a -> bool end
  instance (C bool) let test x = false end
end
open A
val f : forall 'a ''w. C 'a; ''w >= 1 => vector 'a ''w -> bool
open B
let f v = let test = A.test v.[0] in test
assert frozen : f [|true|]"

private def inactive := "class (Proof 'a) val {ocaml} hidden : 'a -> bool end
instance (Proof bool) let hidden x = x end
val f : forall 'a ''w. Proof 'a; ''w >= 1 => vector 'a ''w -> 'a
let f v = v.[0]
assert ok : f [|true|]"

-- A target replacement applies at an abstract use. Concrete uses
-- still project the selected dictionary, even inside a symbolic body.
private def inlineCase := "class (C 'a) val ok : 'a -> bool end
instance (C bool) let ok x = x end
let inline {hol;isabelle} ok x = false
val abstractUse : forall 'a ''w. C 'a; ''w >= 1 => vector 'a ''w -> bool
let abstractUse v = ok v.[0]
val concreteUse : forall ''w. ''w >= 1 => vector bool ''w -> bool
let concreteUse v = ok v.[0]
assert p : abstractUse [|true|]
assert q : concreteUse [|true|]"

private def dependent := "class (C 'a) val choose : 'a -> bool end
class (D 'a) val test : 'a -> bool end
default_instance forall 'a. (C 'a) let choose x = false end
module M = struct
  default_instance forall 'a. D 'a => (C 'a) let choose x = test x end
end
open M
val whole : forall ''w. vector bool ''w -> bool
let whole v = choose v"

-- Without the bridging hook a lowered selector is still reserved.
-- A product of the right Core type is no substitute for a class instance.
private def forged (t : Surface.Target) : Bool :=
  let a := (Adapter.adapter t .unit).combine (Classes.Adapter.adapter t D) rfl
  let src := "class (C 'a) val meth : 'a -> bool end
    val leak : forall ''n. vector bool ''n -> bool
    let leak v = meth ((fun (x : bool) -> x),true) true"
  match linkSourcesWith _ D a.hooks [("bad.lem", src)] with
  | .error d => d.message.contains "reserved ordinary" && !(run t [] src).isOk
  | .ok _ => false

private def rejects (t : Surface.Target) (base : Sources) (src msg : String) : Bool :=
  match run t base src with
  | .error d => d.message.contains msg
  | .ok _ => false

private def negatives (t : Surface.Target) : List Bool := [
  rejects t lib (same.replace "''n >= 1" "''n >= 0") "strict index",
  rejects t lib (same.replace "''n >= 1" "''n >= 1, ''n = 0") "witness",
  rejects t lib (same.replace "Eq 'a; " "") "missing dictionary",
  rejects t lib (same.replace "Eq 'a;" "Eq 'a, Eq 'a;") "duplicate constraint",
  rejects t lib (same.replace "Eq 'a;" "Eq ''n;") "numeric class",
  rejects t lib (same ++ "\nlet bad = same ([||] : vector bool 0) true") "constraints",
  rejects t lib (same ++ "\nlet bad = firstEq [|#1|] #0") "missing dictionary",
  rejects t lib (same ++ "\nlet forward = firstEq") "explicit numeric signature",
  rejects t lib (same ++ "\nlet forward v x = same v x") "explicit numeric signature",
  rejects t lib (same.replace "v.[0] = x" "v = v") "symbolic size",
  rejects t lib (same.replace "v.[0] = x" "let t = v.[0 .. 2] in t.[0] = x") "slice end",
  rejects t [] (shadow.replace "A.test v" "B.test v") "missing dictionary",
  rejects t [] (twins.replace "R 'x, L 'x;" "L 'x;") "missing dictionary",
  rejects t [] dependent "default with prerequisites",
  rejects t [] (inactive ++ " assert bad : hidden true") "unbound value",
  rejects t [] (inactive ++ " let bad = f [|#1|]") "missing dictionary"
]

-- A length occurring only in the range and in the body must be
-- supplied explicitly. Different instances have identical Core types.
private def atIndex := "open import Basic_classes
val nth [`pick`] : forall ''i 'a ''w. Eq 'a; ''w >= ''i + 1 => vector 'a ''w -> 'a -> bool
let nth v x = isEqual v.[''i] x"

private def typed (t : Surface.Target) : Bool := Id.run do
  let a := checker t
  let .ok seed := linkSourcesWith _ D a.hooks (("select.lem", atIndex) :: lib) | return false
  let .ok more := parseSources [("use.lem", "include import Select let later = true")] | return false
  let .ok dev := linkAfter a.hooks seed.development more | return false
  have h₁ : (Adapter.rules t .unit).target = (Classes.Adapter.rules t).target := rfl
  have h₂ : ((Adapter.rules t .unit).union (Classes.Adapter.rules t) h₁).target = (rules t .unit).target := rfl
  have h₃ : (combined t .unit).target = (Pattern.Linker.rules t D).target := rfl
  let out := Elaboration.Component.left (D := D) h₃
  let cls := ((Elaboration.Component.right h₁).trans (.left h₂)).trans out
  let mix := (Elaboration.Component.right h₂).trans out
  let pick := fun (sizes : List Nat) (args : List (Core.Ty 0)) => do
    let path : Surface.Path := ⟨⟨default, "Use"⟩, [⟨default, "pick"⟩]⟩
    let u ← (specialize cls mix dev path sizes args (.arr (Vector.vec .bool 2) (.arr .bool .bool))).toOption
    let f := @Core.Term.value _ D _ _ (dev.world.runtimeAt dev.files.extension.types_eq) u.term Fin.elim0
    return (show Bool from f (fun j => j.val == 0) true)
  return pick [0, 2] [.bool] == some true && pick [1, 2] [.bool] == some false &&
    (pick [2, 2] [.bool]).isNone && (pick [0, 1] [.bool]).isNone &&
    (pick [2] [.bool]).isNone && (pick [0, 2] []).isNone && (pick [0, 2] [.nat]).isNone

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t lib vectorCases).toOption == some [true, false, true, false, false, true, true] &&
  (run t lib rowEq).toOption == some [true, false] &&
  (run t [] twins).toOption == some [false, true] &&
  (run t [] precedence).toOption == some [false, true, false, false, false] &&
  (run t [] inlineCase).toOption == some [false, true] &&
  (run t [] shadow).toOption == some [true] &&
  (run t [] inactive).toOption == some [true] &&
  (negatives t).all id && forged t && typed t

/-- Clients for the pinned identity backend and the prepared expression adapter. -/
public def comparisons : List (String × String × Bool × Option (List Bool)) := [
  ("element", same, true, some [true, false]),
  ("sliceCall", vectorCases, false, some [true, false, true, false, false, true, true]),
  ("weakIndex", same.replace "''n >= 1" "''n >= 0", true, none),
  ("missingEq", same.replace "Eq 'a; " "", false, none),
  ("wrongKind", same.replace "Eq 'a;" "Eq ''n;", false, none),
  ("emptyInstance", same ++ "\nlet bad = same ([||] : vector bool 0) true", false, none)]

public def extracts : List String := [bools, eq, boolEq]

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Tests
