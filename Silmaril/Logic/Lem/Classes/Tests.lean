module

import Silmaril.Logic.Lem.Classes.Link.Thms
import Silmaril.Logic.Lem.Classes.Examples
import Silmaril.Logic.Lem.Surface.Defs
meta import Silmaril.Logic.Lem.Classes.Examples
meta import Silmaril.Logic.Lem.Surface.Defs

namespace Silmaril.Logic.Lem.Classes
open Core

private def parseOne (text : String) : Option Surface.Decl := do
  let file ← (Surface.parseFile text).toOption
  let [d] := file.decls | none
  return d

private def eqSource := "class (Eq 'a)
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end"

private def boolSource := "instance (Eq bool)
  let (<>) a b = not (equiv a b)
  let (=) = equiv
end"

private def listSource := "instance forall 'x. Eq 'x => (Eq (list 'x))
  let (=) = listEqual
  let (<>) xs ys = not (listEqual xs ys)
end"

private def eqLists (xs ys : List Bool) (b := boolSource) (l := listSource) : Option (Bool × Bool) := do
  Examples.runEq (← parseOne eqSource) (← parseOne b)
    (← parseOne "let inline listEqual = listEqualBy (=)") (← parseOne l) xs ys

#guard eqLists [] [] == some (true, false)
#guard eqLists [true, false] [true, false] == some (true, false)
#guard eqLists [true] [false] == some (false, true)
#guard eqLists [true] [true, false] == some (false, true)

private def lookupEq : Option Source.Lookup := do
  let c ← (Source.readClass 16 ["Demo"] (← parseOne eqSource)).toOption
  return fun p => if Elaboration.components p == ["Eq"] then some c.val else none

private def validInstance (text : String) : Bool := (do
  let lookup ← lookupEq
  let d ← parseOne text
  return (Source.readInstance lookup 16 d).isOk : Option Bool).getD false

#guard validInstance boolSource
#guard validInstance listSource
#guard !(validInstance "instance (Eq bool) let (=) = equiv end")
#guard !(validInstance "instance (Eq bool) let (=) = equiv let (=) = equiv end")
#guard !(validInstance "instance (Eq bool) let (=) = equiv let wrong = equiv end")
#guard !(validInstance "instance (Eq (list bool)) let (=) = equiv let (<>) = equiv end")
#guard !(validInstance "default_instance (Eq bool) let (=) = equiv let (<>) = equiv end")
#guard !(validInstance "instance forall 'a. (Eq 'a) let (=) = equiv let (<>) = equiv end")

-- Both declarations have valid headers. Failure must come from the bodies.
private def wrongMethod := "instance (Eq bool) let (=) = equiv let (<>) = not end"
private def missingEq := "instance forall 'x. (Eq (list 'x))
  let (=) = listEqual
  let (<>) xs ys = not (listEqual xs ys)
end"

#guard validInstance wrongMethod && (eqLists [] [] wrongMethod).isNone
#guard validInstance missingEq && (eqLists [] [] boolSource missingEq).isNone

private def prefixOf (text : String) : Option (List Nat) := do
  let .spec _ _ s := (← parseOne text).val | none
  let sig ← (Source.signature (← lookupEq) 16 s).toOption
  return sig.needs.map (·.param.val)

#guard prefixOf "val test : forall 'a 'b. Eq 'b, Eq 'a => 'a -> 'b -> bool" == some [1, 0]
#guard (prefixOf "val test : forall 'a. Eq 'a, Eq 'a => 'a -> bool").isNone
#guard (prefixOf "val test : forall 'a. Eq 'b => 'a -> bool").isNone
#guard (prefixOf "val test : forall 'a. Unknown 'a => 'a -> bool").isNone

private def fieldAt (target : Surface.Target) (name : String) : Option Nat := do
  let d ← parseOne "class (C 'a)
    val {ocaml; coq} m [`alias`] : 'a -> bool
    val {coq} alias : 'a -> bool
    end"
  let c ← (Source.readClass 16 [] d).toOption
  return (← Source.method? c target name).val

#guard fieldAt .ocaml "alias" == some 0
#guard (fieldAt .coq "alias").isNone
#guard (fieldAt .hol "m").isNone

private def inlineCheck : Option Bool := do
  let d ← parseOne "class inline (Test 'a) val test : 'a -> bool end"
  let c ← (Source.readClass 16 [] d).toOption
  let i ← Source.method? c .ocaml "test"
  let .spec _ _ s := (← parseOne "val f : forall 'a. Test 'a => 'a -> bool").val | none
  let B : Backend Examples.initial.frag := ⟨Examples.initial.data, [], 8⟩
  return !(Source.signature (fun _ => some c.val) 16 s).isOk &&
    (B.infer (.global (.method c.val i))).isNone

#guard inlineCheck == some true

local instance : TypeModel := TypeModel.unit

/-- Like MapKeyType from SetType, this default forwards a method from
a different class. The old and new implementations deliberately disagree. -/
private def overlapping (x y : Bool) : Option (Bool × Bool × Bool) := do
  let eq ← (Source.readClass 16 [] (← parseOne eqSource)).toOption
  let c ← (Source.readClass 16 [] (← parseOne "class (Same 'a) val same : 'a -> 'a -> bool end")).toOption
  let lookup : Source.Lookup := fun p => match Elaboration.components p with
    | ["Eq"] => some eq.val
    | ["Same"] => some c.val
    | _ => none
  let b ← (Source.readInstance lookup 16 (← parseOne boolSource)).toOption
  let old ← (Source.readInstance lookup 16 (← parseOne "instance (Same bool) let same = (<>) end")).toOption
  let new ← (Source.readInstance lookup 16 (← parseOne
    "default_instance forall 'a. Eq 'a => (Same 'a) let same = (=) end")).toOption
  let w := Examples.initial
  let B : Backend w.frag := ⟨w.data, [], 8⟩
  let u ← b.val.factory B (fun _ => Examples.expr w Examples.boolGlobals)
  let w₁ := w.extend ["eqBool"] _ u
  let (B₁, _) ← b.val.install w B u ["eqBool"]
  let a ← Source.method? eq .ocaml "="
  let b ← Source.method? eq .ocaml "<>"
  let methods := fun (F : Fragment) =>
    ([("=", ⟨_, .method eq.val a⟩), ("<>", ⟨_, .method eq.val b⟩)] : Examples.Globals F)
  let v ← old.val.factory B₁ (fun _ => Examples.expr w₁ (methods _))
  let w₂ := w₁.extend ["old"] _ v
  let (B₂, _) ← old.val.install w₁ B₁ v ["old"]
  let t ← new.val.factory B₂ (fun _ => Examples.expr w₂ (methods _))
  let w₃ := w₂.extend ["new"] _ t
  let B₃ := (← new.val.install w₂ B₂ t ["new"]).1
  let i ← Source.method? c .ocaml "same"
  let q : Qualified := ⟨⟨0, Examples.cmp .bool⟩, []⟩
  let original : Body (source w₂.frag) q.plain ←
    Inference.check (F := source w₂.frag) Fin.elim0 (.global (.method c.val i)) q.plain.body
  let before ← B₂.close q original
  let after ← B₃.check q (.global (.method c.val i))
  let saved : Body w₃.frag q.lower := before.map Hom.left
  -- Late dictionary insertion can reconsider even an earlier use site.
  let again ← B₃.close q (original.map (Symbol.map Hom.left))
  let run := fun (t : Body w₃.frag q.lower) => t.value w₃.model Fin.elim0 x y
  return (run saved, run again, run after)

#guard overlapping true true == some (false, true, true)
#guard overlapping true false == some (true, false, false)

private def mapKey (x y : Bool) : Option Ordering := do
  let s ← parseOne "class (SetType 'a) val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering end"
  let b ← parseOne "instance (SetType bool) let setElemCompare = boolCompare end"
  let m ← parseOne "class (MapKeyType 'a) val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering end"
  let d ← parseOne "default_instance forall 'a. SetType 'a => (MapKeyType 'a)
    let mapKeyCompare = setElemCompare
    end"
  Examples.runCompare s b m d x y

#guard mapKey false true == some .lt
#guard mapKey true false == some .gt
#guard mapKey false false == some .eq
#guard mapKey true true == some .eq

end Silmaril.Logic.Lem.Classes
