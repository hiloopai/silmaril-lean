module

import Silmaril.Logic.Lem.Numeric.Adapter.Defs
meta import Silmaril.Logic.Lem.Numeric.Adapter.Defs
import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs
import Silmaril.Logic.Lem.Numeric.Tests
meta import Silmaril.Logic.Lem.Numeric.Tests

/-! # Parsed Lem files in the standard numeric development -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Tests

open Elaboration (Sources Check Key linkSourcesWith)

private abbrev D := Core.TypeModel.unit

private def run (src : Sources) (target : Surface.Target := .hol) : Check (List (Key × Bool)) :=
  (linkSourcesWith (rules target D) (Vector.types D) (adapter target D).hooks src).map fun b =>
    b.development.claims.map fun c => (c.key, c.run)

private def single (src : String) := run [("test.lem", src)]

private def rejects (src why : String) := match single src with
  | .error d => d.message.contains why
  | .ok _ => false

private def direct := "let v = [|false;true;false|]
  assert center : (v.[1 .. 2]).[0]
  assert first : v.[0]"

#guard (single direct).toOption == some [(["Test", "center"], true), (["Test", "first"], false)]
#guard rejects "let v = [|true|].[1]" "outside"
#guard rejects "let v = [|true|].[1 .. 0]" "slice"
#guard rejects "let v = [|true|].[0 .. 2]" "slice"
#guard rejects "let v = [|true;#1|]" "mismatch"
#guard rejects "let x = true.[0]" "vector"

private def fixed := "val at [`other`] : vector bool (1 + 1) -> bool
  let at (v : vector bool 2) = v.[1]
  let identity (x : vector bool 2) = (x : vector bool 2)
  assert q : other (identity [|false;true|])
  val empty : vector bit 0 let empty = [||]"

#guard (single fixed).toOption == some [(["Test", "q"], true)]
#guard rejects "val x : vector bool 2 let x = [|true|]" "mismatch"
#guard rejects "val x : vector bool 2" "no active definition"

-- Coincident carriers and identical unqualified spellings cannot
-- authorize a conversion across module boundaries.
private def box (moduleName : String) : Core.TypeCtor := ⟨[moduleName], "box", 1, 1⟩

private def boxScheme : Scheme 1 1 :=
  ⟨[.le (.lit 1) (.var 0)], .named (box "A") (fun _ => .var 0)
    (fun _ => .vector (.param 0) (.var 0))⟩

private def boxCall (moduleName : String) (w₁ w₂ : Nat) : Option (Core.Ty 0 × Nat) := do
  let actual : Ty 0 0 := .named (box moduleName) (fun _ => .lit w₁) (fun _ => .vector .bool (.lit w₂))
  let m ← (select boxScheme [] [(boxScheme.body, actual)] default).toOption
  return ((m.types 0).erase Fin.elim0, (m.sizes 0).eval Fin.elim0)

#guard boxCall "A" 3 3 == some (.bool, 3)
#guard (boxCall "A" 3 2).isNone
#guard (boxCall "A" 0 0).isNone
#guard (boxCall "B" 3 3).isNone

-- The other component supplies the string literals. Evaluate the vector
-- elements in the combined designated runtime after a later ordinary definition.
private def scalarCase : Option (List UInt8) := do
  let base := Vector.types D
  let model := Library.Scalar.types base
  let hooks := ((adapterAt .hol model (Vector.types_eq model rfl rfl)).combine
    (Library.Adapter.adapter .hol base) rfl).hooks
  let src := "val v : vector string 2 let v = [|\"A\";\"B\"|] let x = v.[1]"
  let .ok d := linkSourcesWith _ _ hooks [("str.lem", src)] | none
  let b := d.development
  let x ← (b.exported ⟨⟨default,"Str"⟩,[⟨default,"x"⟩]⟩ Library.Scalar.string).toOption
  return @Core.Term.value _ model _ _ (b.world.runtimeAt b.files.extension.types_eq) x.term Fin.elim0

#guard scalarCase == some [66]

private def library := ("base.lem", "module N = struct
  val first [`head`] : forall 'a ''w. ''w >= 1 => vector 'a ''w -> 'a
  let first v = v.[0]
  val cut : forall 'a ''m ''n ''p. ''p = ''m + ''n => vector 'a ''p -> vector 'a ''n
  let cut v = v.[''m .. ''p]
  let id x = x
end")

private def consumer := ("use.lem", "import Base module Q = Base.N open Q
  val indirect : forall ''w. ''w >= 1 => vector bool ''w -> bool
  let indirect v = let y = Q.id v in if head y then first v else false
  val tail : vector bool 1 let tail = cut [|true;false|]
  assert a : first [|true|]
  assert b : Q.head tail
  assert c : indirect [|true;false|]
  assert d : first [|false;true;true|]
  let apply f = f true
  assert e : apply (fun first -> first)")

private def expected : List (Key × Bool) :=
  [(["Use","a"], true), (["Use","b"], false), (["Use","c"], true),
    (["Use","d"], false), (["Use","e"], true)]

#guard (run [consumer, library]).toOption == some expected
#guard (run [consumer, library] .isabelle).toOption == some expected

-- Original annotations from the pinned tests/ident_backend/basic_type.lem.
private def implicit := "let test11 ( x : vector bool ''a) = x
let test14 ( x : vector bool (''a + ''b) ) = x
let test15 ( x : vector bool (''a + (2 * ''b)) ) = x
let test16 (x : vector bool 8 ) = (test11 x)
let test19 ( x : vector bool (''a + (''b + ''a)) ) = test11 (x.[ 0 .. ''a])"

private def annotated := implicit ++ "
val v : vector bool 1 let v = test19 [|true;false;false|]
assert p : v.[0]"

#guard (single implicit).isOk
#guard (single annotated).toOption == some [(["Test","p"], true)]
#guard Numeric.Tests.referenceCases.all fun (_, text, _, accepted) => (single text).isOk == accepted

/-- Acceptance from the common source linker on the exact pinned inputs. -/
public def referenceCases : List (String × String × Bool × Bool) :=
  let all := Numeric.Tests.referenceCases ++
    [("implicit", implicit, true, true), ("annotated", annotated, false, true)]
  all.map fun (name, src, expected, _) => (name, src, expected, (single src).isOk)

private def targetCase := ("test.lem", "val pick : forall ''n. ''n >= 1 => vector bool ''n -> bool
  let {hol} pick v = v.[0]
  let ~{hol} pick v = false
  assert ok : pick [|true|]")

#guard (run [targetCase] .hol).toOption == some [(["Test","ok"], true)]
#guard (run [targetCase] .ocaml).toOption == some [(["Test","ok"], false)]

private def hd := "val head : forall 'a ''n. ''n >= 1 => vector 'a ''n -> 'a let head v = v.[0] "

#guard rejects (hd ++ "let bad = head ([||] : vector bool 0)") "constraints"
#guard rejects (hd ++ "val f : forall ''w. vector bool ''w -> bool let f v = head v") "constraints"
#guard rejects (hd ++ "val f : bool let f = head [|#1|]") "type arguments"
#guard rejects "val f : forall ''n. ''n = 0, ''n >= 1 => bool let f = true" "witness"
#guard rejects "val f : forall ''n. nat let f = ''n val x : nat let x = f" "undetermined"
#guard rejects "val f : forall ''n. bool let {ocaml} f = true" "definition"
#guard rejects "val f : forall ''n. bool module M = struct let f = true end" "definition"
#guard rejects "val f : forall ''n. bool let f = f" "preceding"
#guard rejects "val f : forall 'a ''n. Eq 'a; ''n >= 1 => vector 'a ''n -> 'a let f v = v.[0]" "constrained"

private def path (modName name : String) : Surface.Path :=
  ⟨⟨default, modName⟩, [⟨default, name⟩]⟩

-- Two distinct instances can erase to the very same Core scheme.
private def external : Bool := Id.run do
  let source := "val size : forall ''n. ''n >= 1 => nat let size = ''n
    val nth [`pick`] : forall ''i 'a ''w. ''w >= ''i + 1 => vector 'a ''w -> 'a
    let nth v = v.[''i]
    let ok = true"
  let .ok typed := linkSourcesWith (rules .hol D) (Vector.types D) (adapter .hol D).hooks
    [("a.lem", source)] | return false
  let .ok files := Elaboration.parseSources [("b.lem", "include import A let later = ok let sizeOf = size")] | return false
  let .ok dev := Elaboration.linkAfter (adapter .hol D).hooks typed.development files | return false
  let use := fun name (sizes : List Nat) (types : List (Core.Ty 0)) => do
    let e ← (specialize (Elaboration.Component.refl (D := Vector.types D) _).rules dev
      (path "B" name) sizes types .nat).toOption
    return (show Nat from @Core.Term.value _ dev.world.types _ _ dev.world.runtime e.term Fin.elim0)
  let pick := fun (i width : Nat) => do
    let e ← (specialize (Elaboration.Component.refl (D := Vector.types D) _).rules dev
      (path "B" "pick") [i, width] [.nat] (.arr (Vector.vec .nat 3) .nat)).toOption
    let f := @Core.Term.value _ (Vector.types D) _ _ (dev.world.runtimeAt dev.files.extension.types_eq)
      e.term Fin.elim0
    return (show Nat from f (fun j => 5 + j.val))
  return pick 1 3 == some 6 && pick 2 3 == some 7 && (pick 3 3).isNone && (pick 2 4).isNone &&
    ["size", "sizeOf"].all fun name => use name [1] [] == some 1 && use name [37] [] == some 37 &&
      (use name [0] []).isNone && (use name [] []).isNone && (use name [1] [.nat]).isNone

#guard external

-- Continue a certified chain under a union policy. Both components retain
-- their own primitive inclusion, and installer priority can change at import.
private def combined : Bool := Id.run do
  let a := adapter .hol D
  let r := rules .hol D
  let i := Elaboration.Component.right (a := r) (b := r) (D := Vector.types D) rfl
  let .ok seed := linkSourcesWith _ _ (a.combine a rfl).hooks [library] | return false
  let .ok files := Elaboration.parseSources [consumer] | return false
  let .ok b := Elaboration.linkAfter (a _ i) seed.development files | return false
  return b.claims.map (fun c => (c.key, c.run)) == expected &&
    (b.world.lookup ["Base", "N", "first"]).isNone

#guard combined

end Silmaril.Logic.Lem.Numeric.Adapter.Tests
