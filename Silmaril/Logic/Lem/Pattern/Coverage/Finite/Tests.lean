module
import Silmaril.Logic.Lem.Pattern.Vector.Coverage.Thms
import Silmaril.Logic.Lem.Pattern.Coverage.Finite.Thms
import Silmaril.Logic.Lem.Pattern.Occurrence.Thms
import Silmaril.Logic.Lem.Pattern.Partial.Standard
meta import Silmaril.Logic.Lem.Pattern.Partial.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Finite tests at distinct positions of the same type -/

namespace Silmaril.Logic.Lem.Pattern.Coverage.Finite.Tests
open Core
open scoped Shallow
-- Compile parsed arms with the actual numeric projections. All four
-- flag combinations are witnessed without inspecting either payload.
section
local instance types : TypeModel := Numeric.Vector.types TypeModel.unit
local instance observations : Observations :=
  Datatype.Adapter.Coverage.observations (Vector.table { lookup := fun _ => none } (base := TypeModel.unit) rfl)
private theorem reads : observations.named Numeric.vectorHead = Vector.read TypeModel.unit := by
  unfold observations
  rw [Datatype.Adapter.Coverage.unfolding]
  rfl
private abbrev frag := (Data.fragment.sum Primitives.fragment).sum (Lists.fragment.sum Numeric.Vector.fragment)
private def model : Model frag := (Data.model.sum Primitives.model).sum (Lists.model.sum (Numeric.Vector.model TypeModel.unit))
private def vectors : Includes model (Numeric.Vector.model TypeModel.unit) := ⟨Hom.right.comp Hom.right, rfl⟩
private def context : Expression.Context (O := observations) model 1 where
  ns := Elaboration.Namespace.mk [] [] []
  lookup _ := none
  lists := ⟨Hom.left.comp Hom.right, rfl⟩
  resolver :=
    { data := ⟨Hom.left.comp Hom.left, rfl⟩
      primitives := ⟨Hom.right.comp Hom.left, rfl⟩
      vector? := Vector.info? reads vectors }

private def files := lem_files% ["choice.lem" =>
  "let pick = function
       [| (true,x); (_,y) |] -> x
     | [| (_,x); (true,y) |] -> y
     | [| (false,x); (false,y) |] -> x end"]
private def ty : Ty 1 := .arr (Numeric.Vector.vec (.prod .bool (.param 0)) 2) (.param 0)
private def term : Option (Closed frag ty) := do
  let [f] := files.val | none
  let [⟨_, .value (.plain _ b)⟩] := f.decls | none
  return (← (context.binding 64 b ty).toOption).2
set_option maxRecDepth 4096 in
private def code := term.get (by lem_rfl)
private def pick (A : HOL.Pointed) (a b : Bool) (x y : A.carrier) : A.carrier :=
  code.value model (fun _ => A) (fun i => if i.val = 0 then (a,x) else (b,y))
example (A : HOL.Pointed) (a b : Bool) (x y : A.carrier) :
    pick A a b x y = (if a then x else if b then y else x) := by
  cases a <;> cases b <;> lem_rfl

end

-- No path can stand in for a different column. In particular, covering
-- each column separately with the diagonal rows is insufficient.
open Datatype.Adapter.Coverage (slotPath)
private def diagonal : List Cube :=
  [[(slotPath 0, false), (slotPath 1, false)], [(slotPath 0, true), (slotPath 1, true)]]

example : Cube.specialize [(slotPath 0, true)] diagonal = [[(slotPath 1, true)]] := by decide
example : ¬ Cube.Total diagonal := by
  rw [← Cube.covers_iff (Nat.le_refl _)]
  decide

open Elaboration
private def run (t : Surface.Target) (src : String) (point := false) : Check (List Bool) := do
  let fs ← parseSources [("matrix.lem",src)]
  match Standard.prepare t fs with
  | .error e => .error e
  | .ok p =>
    if point then (linkFilesWith _ _ p.pointHooks fs).map fun b => b.claims.map Claim.run
    else (linkFilesWith _ _ p.hooks fs).map fun b => b.claims.map Claim.run

private def items := "type item 'a = Empty | Box of 'a | Bag of list 'a
val first : forall 'a. vector (item 'a * 'a) 2 -> 'a
let first v = match v with
  [| (Empty, a); _ |] -> a
| [| (Box x, _); _ |] -> x
| [| (Bag [], _); (_, b) |] -> b
| [| (Bag [y], _); _ |] -> y
| [| (Bag (_ :: z :: _), _); _ |] -> z
end
assert empty : first [|(Empty,true);(Empty,false)|]
assert box : first [|(Box false,true);(Empty,true)|]
assert nil_case : first [|(Bag [],false);(Box false,true)|]
assert one : first [|(Bag [false],true);(Empty,true)|]
assert more : first [|(Bag [false;true;false],false);(Empty,false)|]"

private def shelves := "type shelf 'a = Closed | Open of 'a
val pick : forall 'a. 'a * list (shelf (vector (bool * 'a) 2)) -> 'a
let pick a = match a with
    (a, []) -> a
  | (a, Closed :: _) -> a
  | (_, Open [| (true,x); (_,y) |] :: _) -> x
  | (_, Open [| (_,x); (true,y) |] :: _) -> y
  | (_, Open [| (false,x); (false,y) |] :: _) -> x end
assert overlap : pick (false, [Open [|(true,true);(true,false)|]])
assert other : pick (true, [Open [|(false,true);(true,false)|]])
assert neither : pick (false, [Open [|(false,true);(false,false)|]])
assert empty : pick (true, [])
assert closed : pick (false, [Closed])"

private def zero := "val z : vector bool 0 -> bool
let z v = match v with | _ -> true end
assert zero : z [| |]"

private def partialRows := "val k : vector bool 2 -> bool
let k v = match v with | [|false; false|] -> true | [|true; true|] -> true end
assert hit : k [|true;true|]
assert miss : k [|false;true|]"

private def badIndex := "val k : vector bool 2 -> bool
let k v = match v with | [|false; x|] -> x | [|true; _|] -> v.[2] end"

private def positives := [
  (items, [true,false,true,false,true]),
  (shelves, [true,false,true,true,false]),
  (shelves.replace "(_,y) |] :: _) -> x" "(_,y) |] :: _) -> y", [false,false,true,true,false]),
  (zero, [true])]

private def uncovered := [
  items.replace "| [| (Box x, _); _ |] -> x" "",
  items.replace "| [| (Bag [y], _); _ |] -> y" "",
  partialRows]

private def invalid := [
  (shelves.replace "(false,y)" "(false,x)", "duplicate pattern binding"),
  (shelves.replace "(true,x); (_,y)" "(true,x)", "vector length mismatch"),
  (badIndex, "index outside vector")]

private def rejects (res : Check (List Bool)) (reason : String) : Bool :=
  match res with
  | .ok _ => false
  | .error e => e.message == reason

#guard [Surface.Target.hol, .isabelle].all fun t =>
  positives.all (fun (src, expected) =>
    (run t src).toOption == some expected && (run t src true).toOption == some expected) &&
  uncovered.all (fun src => rejects (run t src) "pattern coverage unproved") &&
  (run t partialRows true).toOption == some [true,false] &&
  invalid.all (fun (src, msg) => rejects (run t src) msg && rejects (run t src true) msg)

end Silmaril.Logic.Lem.Pattern.Coverage.Finite.Tests
