module

import Silmaril.Logic.Lem.Sugar.Source.Meaning.Standard
import Silmaril.Logic.Lem.Sugar.Standard.Defs
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms
meta import Silmaril.Logic.Lem.Sugar.Source.Meaning.Standard
meta import Silmaril.Logic.Lem.Sugar.Standard.Defs
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms
meta import Lean.Util.CollectAxioms

/-! # Reading linked sugar with mixed children and shadowed names -/

namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Tests
open Core Elaboration Reconstruction.Expression

private def sources : Sources := [
  ("seq.lem", "type t 'a = list 'a
    val return : forall 'a. 'a -> list 'a
    let return x = [x]
    val bind : forall 'b 'a. list 'a -> ('a -> list 'b) -> list 'b
    let bind xs f = [y | forall (x MEM xs) (y MEM f x) | true]"),
  ("use.lem", "import Seq module M = Seq
    val seq : list bool
    let seq = do M (x,y) <- [(true,false)]; x <- [y]; in [x;y] end
    val skip : list bool
    let skip = do M in [true] end
    val empty : set bool
    let empty = {}
    val all : set bool
    let all = {x | true}
    val pairs : set (bool * bool)
    let pairs = {(true,true); (true,false); (true,true)}
    val image : set bool
    let image = {y | forall ((true,y) IN pairs) | exists (x MEM seq). x}
    val query : bool
    let query = forall x (y IN ({x; false} : set bool)). exists (x MEM [y]). x
    val mixed : list bool
    let mixed = [match b with true -> [|false;true|].[1] | false -> false end
      | forall ((true,b) MEM [(true,true); (false,false); (true,true)]) | b]"),
  ("client.lem", "import Use module A = Use")]

private def inspect {target} (d : Lem.Standard.Linked target sources) : Job → Option Bool
  | .definition key _ (some sig) _ => some <| Id.run do
    let b := d.development
    let w := b.world
    let p := d.prepared
    let hr := b.files.extension.rules_eq
    let hd := b.files.extension.types_eq
    let other := Read.Mixed.standard d
    let prop := fun ns =>
      (standard p (.refl _) w hr hd ns sig.params).sum (Read.Mixed.proposer other sig.params ns 64)
    let path := if key.head? == some "Use" then ["Client","A"] ++ key.tail else key
    let some v := Read.definition? b path sig _ _ (fun ns => (prop ns).step) 64 | return false
    return v.value.key == key && v.rhs.span.start.file == (if path == key then "seq.lem" else "use.lem")
  | _ => none

private def trial (target : Surface.Target) :=
  (Lem.Standard.linkSources target sources).map fun d =>
    d.development.files.jobs.filterMap (inspect d)

#guard (trial .hol).toOption == some (List.replicate 10 true)
#guard (trial .isabelle).toOption == some (List.replicate 10 true)

-- A successful proposal alone cannot certify even same-typed children.
-- Some of these pairs also compute equal mathematical results.
private def alternatives : Sources := [("test.lem", "
  let xs = [true;false;true]
  let ys = [false;true;true]
  let s = {true;false;true}
  let t = {false;true;true}
  let q = forall x. exists (x MEM [x]). x
  let outer = forall x. exists (y MEM [x]). x
  let both = forall x. forall (x MEM [x]). x
  let left = [x | forall ((true,x) MEM [(true,true)]) | false]
  let right = [x | forall ((x,true) MEM [(true,true)]) | false]
  let branch = [false | forall ((true,x) MEM [(true,true)]) | x]")]

private def compare (target : Surface.Target) : Option (List (Option Nat × Bool)) := do
  let .ok d := Lem.Standard.linkSources target alternatives | none
  let w := d.development.world
  let run := fun (src impl : String) => do
    let (ns, rhs) ← d.development.files.jobs.findSome? fun
      | .definition k ns _ rhs => if k == ["Test",src] then some (ns,rhs) else none
      | _ => none
    let ⟨⟨0, a⟩, _, _, t, _⟩ ← w.bodyAt ["Test",impl] | none
    let f := standard d.prepared (.refl _) w d.development.files.extension.rules_eq
      d.development.files.extension.types_eq ns []
    let prop := f ⟨[], Fin.elim0, rhs.val, a⟩ t
    let reader := Read.read w ns _ _ f.step 32
    return (prop.map (·.count), (prop.bind (·.read? reader)).isSome)
  [("xs","xs"), ("ys","xs"), ("s","s"), ("t","s"), ("q","q"), ("outer","q"), ("both","q"),
    ("left","left"), ("right","left"), ("branch","left")].mapM fun (x,y) => run x y

private def expected : List (Option Nat × Bool) :=
  [(some 3, true), (some 3, false), (some 3, true), (some 3, false),
    (some 1, true), (some 1, false), (some 1, false), (some 3, true), (none, false), (some 3, false)]

#guard compare .hol == some expected
#guard compare .isabelle == some expected

-- The chosen completion is a fixed polymorphic symbol with a comparator.
-- The strict reader must decline the very same saved term.
private def refutable (target : Surface.Target) : Option Bool := do
  let lib ← sources.head?
  let files ← (parseSources [lib, ("u.lem", "import Seq
    val choose : list bool let choose = do Seq true <- [false;true]; in [true] end")]).toOption
  let .ok p := Lem.Standard.prepare target files | none
  let _ := p.types
  let m := Sugar.Standard.completion p (·.point)
  let basis := Basis.onWith m (Single.symbolEq arbitraryScheme)
  let c : (basis p.types).frag.Const arbitraryScheme := ⟨.fresh, rfl⟩
  let .ok b := linkFilesWith _ _ (Sugar.Standard.adapter p basis c).hooks files | none
  let hr := b.files.extension.rules_eq
  let hd := b.files.extension.types_eq
  let inc := Sugar.Standard.original basis p.rules (D := p.types)
  let miss := (b.world.includes hr hd).hom _ (.inr c)
  let run := fun x =>
    let prop := fun ns => standard p inc b.world hr hd ns [] none x
    (Read.definition? b ["U","choose"] ⟨[],.list .bool⟩ _ _ (fun ns => (prop ns).step) 16).isSome
  return run (some miss) && !run none

#guard refutable .hol == some true
#guard refutable .isabelle == some true

run_cmd do
  for n in [``form_iff, ``licensed, ``realizes, ``observed, ``installed, ``propose, ``standard_licensed] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Tests
