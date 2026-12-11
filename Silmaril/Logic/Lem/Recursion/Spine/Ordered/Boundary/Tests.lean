module

import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Examples
meta import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
meta import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Examples

/-! # Positive and negative checks on the Standard file pipeline -/

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Tests
open Core Elaboration
open Library.Word.Bodies.Text (original)

private def lists := original Examples.files
private def digits := original Ranked.Accumulator.Examples.files
private def change (ss : Sources) (x y : String) := ss.map fun (file, text) => (file, text.replace x y)

private def rejects (ss : Sources) (x y expected : String) :=
  [Surface.Target.hol, .isabelle].all fun t => match Standard.linkSources t (change ss x y) with
    | .ok _ => false
    | .error d => d.message.contains expected

-- In the left-empty case a smaller right list alone does not suffice.
#guard rejects lists "s1 []   s2 bl2'" "s1 [s1] s2 bl2'" "left nil"
#guard rejects lists "s1 []   s2 bl2'" "s1 [] s2 bl2" "right-tail"
#guard rejects lists "s1 bl1' s2 []" "s1 bl1 s2 []" "left-tail"
#guard rejects lists "(n-1) s bl'" "(n-1) s bl" "descent"
#guard rejects lists "if n = 0 then []" "if n = 0 then boolListFrombitSeqAux n s bl" "before list match"
#guard rejects digits "remainder / 2" "remainder / 1" "quotient"
#guard rejects digits "let (/) = naturalDiv" "let (/) x y = if naturalLess x y then x else y" "quotient"
#guard rejects digits "remainder > 0" "remainder = 0" "quotient"

private def renamed (t : Surface.Target) : Bool := Id.run do
  let .ok l := Standard.linkSources t (change (change lists "bitSeqBinopAux" "joinSides") "boolListFrombitSeqAux" "fill") | return false
  let some v := Shallow.value? l.development ["Word","fill"] ⟨1, Examples.padTy⟩ | return false
  let f : Nat → Nat → List Nat → List Nat := v.apply (fun _ => ⟨Nat, 0⟩)
  let some g := Shallow.value? l.development ["Word","joinSides"] ⟨0, Examples.bothTy⟩ | return false
  let op : Bool → Bool → Bool := fun x y => x && !y
  let both : Examples.Both := g.apply Fin.elim0
  let .ok d := Standard.linkSources t (change digits "boolListFromNatural" "digitLoop") | return false
  let some h := Shallow.value? d.development ["Word","digitLoop"] ⟨0, Library.Word.Bodies.digitsTy⟩ | return false
  let castTypes := d.development.files.extension.types_eq.trans d.prepared.scalars.eq_types.symm
  let go : List Bool → Nat → List Bool :=
    d.development.world.runtimeAt castTypes _ h.symbol Fin.elim0
  return f 2 9 [1,2,3] == [1,2] && f 3 9 [4] == [4,9,9] &&
    both op true [] false [true,false] == [false,true] &&
    both op false [true,true] false [true] == [false,true] &&
    go [true,false] 0 == [false,true] && go [true,false] 6 == [false,true,false,true,true]

#guard renamed .hol
#guard renamed .isabelle

-- The matched head shadows an imported value used in the outer
-- condition. Moving the condition into the row's scope changes this result.
private def scopedGuard : Sources :=
  [("list.lem", "val (::) : forall 'a. 'a -> list 'a -> list 'a
let stop = false"),
   ("client.lem", "open import List
val copy : list bool -> list bool
let rec copy xs = if stop then [] else match xs with
  | [] -> []
  | stop :: tl -> stop :: copy tl
end")]

private def scopeOK (t : Surface.Target) : Bool := Id.run do
  let .ok p := Standard.linkSources t scopedGuard | return false
  let some v := Shallow.value? p.development ["Client","copy"] ⟨0, Examples.bits.arr Examples.bits⟩ | return false
  let f : List Bool → List Bool := v.apply Fin.elim0
  return f [true,false] == [true,false]

#guard scopeOK .hol
#guard scopeOK .isabelle

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Tests
