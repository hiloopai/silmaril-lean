module

import Silmaril.Logic.Lem.Numeric.Link.Thms
import Silmaril.Logic.Lem.Numeric.Word.Thms
import Silmaril.Logic.Lem.Numeric.Vector.Church.Canonical.Defs
meta import Silmaril.Logic.Lem.Numeric.Vector.Church.Canonical.Defs
import Silmaril.Logic.Lem.Numeric.Source.Check
import Silmaril.Logic.Lem.Inference.Thms
import Silmaril.Logic.Lem.Surface.Defs
meta import Silmaril.Logic.Lem.Numeric.Source.Check
meta import Silmaril.Logic.Lem.Numeric.Vector.Thms
meta import Silmaril.Logic.Lem.Inference.Defs
meta import Silmaril.Logic.Lem.Surface.Defs

/-! # Parsed Lem signatures and bindings, universal checks, and concrete observations -/

namespace Silmaril.Logic.Lem.Numeric.Tests

open Elaboration (Check reject)

private abbrev F := Core.Data.fragment.sum Vector.fragment
local instance : Core.TypeModel := Vector.types Core.TypeModel.unit
private def M : Core.Model F := Core.Data.model.sum (Vector.model Core.TypeModel.unit)

-- A fixture driver, leaving file layout and the linker outside the numeric checker.
private def read (src : String) : Check (Source.Signature × Surface.Expr) := do
  let f ← Surface.parseFileNamed "vectors.lem" src
  let [⟨_, .spec name none s⟩, ⟨_, .value (.plain .all b)⟩] := f.decls
    | reject default "expected a signature and binding"
  let some (x, e) := Elaboration.bindingRhs b | reject name.span "unsupported binding"
  unless x.val == name.val do reject x.span "wrong name"
  return ((← Source.signature 64 s).val, e)

private def closed (src : String) : Check (Σ s : Source.Signature, s.scheme.Body F) := do
  let (s, e) ← read src
  let t ← Source.check (s := s) (F := F) (fun _ => none) 64 e
  return ⟨s, t.term⟩

private def fails (src msg : String) : Bool :=
  match closed src with
  | .ok _ => false
  | .error d => d.message.contains msg

/-- Recheck the specialized, erased term using ordinary rank-one inference. -/
private def observe {G : Core.Fragment} (f : Core.Hom F G) (N : Core.Model G)
    (s : Source.Signature) (body : s.scheme.Body G) (sizes : List Nat)
    (args : List (Core.Ty 0)) (a : Core.Ty 0) : Option (Core.Val Fin.elim0 a) := do
  if h : s.params.sizes.length = sizes.length then
    let ν := fun i => sizes.get (Fin.cast h i)
    let ⟨t, u⟩ ← s.scheme.body? (Core.Hom.left.comp f) (Core.Hom.right.comp f) body ν
    let u ← Inference.check Fin.elim0 (Inference.forget u.erase) t.body
    if ht : t.arity = args.length then
      let r : Core.Ref (Elaboration.single t) 0 := ⟨t, .fresh, fun i => args.get (Fin.cast ht i)⟩
      if e : r.type = a then
        return (r.term e).value ((Elaboration.define u).model N) Fin.elim0
      else none
    else none
  else none

private def value (src : String) (sizes : List Nat) (args : List (Core.Ty 0)) (a : Core.Ty 0) :
    Option (Core.Val Fin.elim0 a) := do
  let ⟨s, body⟩ ← (closed src).toOption
  observe (Core.Hom.id F) M s body sizes args a

private def hd := "val head : forall 'a ''w. ''w >= 1 => vector 'a ''w -> 'a let head v = v.[0]"
#guard ((value hd [2] [.nat] (.arr (Vector.vec .nat 2) .nat)).map
  (fun f => show Nat from f (fun i => 5 + i.val))) == some 5

private def nth := "val nth : forall ''i 'a ''w. ''w >= ''i + 1 => vector 'a ''w -> 'a
let nth v = v.[''i]"

#guard ((value nth [1, 3] [.nat] (.arr (Vector.vec .nat 3) .nat)).map
  (fun f => show Nat from f (fun i => 9 + i.val))) == some 10
#guard ((value nth [2, 3] [.bool] (.arr (Vector.vec .bool 3) .bool)).map
  (fun f => show Bool from f (fun i => i.val == 2))) == some true
#guard (value nth [3, 3] [.nat] (.arr (Vector.vec .nat 3) .nat)).isNone
#guard (value nth [1, 3] [.nat] (.arr (Vector.vec .nat 4) .nat)).isNone

private def sectionOf := "val cut : forall 'a ''m ''n ''p. ''p = ''m + ''n =>
  vector 'a ''p -> vector 'a ''n
let cut v = v.[''m .. ''p]"

#guard ((value sectionOf [2, 3, 5] [.nat] (.arr (Vector.vec .nat 5) (Vector.vec .nat 3))).map
  (fun f => show List Nat from List.ofFn (f Fin.val))) == some [2, 3, 4]
#guard ((value sectionOf [3, 0, 3] [.nat] (.arr (Vector.vec .nat 3) (Vector.vec .nat 0))).map
  (fun f => show List Nat from List.ofFn (f Fin.val))) == some []
#guard (value sectionOf [3, 1, 3] [.nat] (.arr (Vector.vec .nat 3) (Vector.vec .nat 1))).isNone

private def pick := "val pick : forall ''n. vector bool (''n + 2) -> bool
let pick x = (x.[''n .. ''n + 2]).[1]"
#guard ((value pick [5] [] (.arr (Vector.vec .bool 7) .bool)).map
  (fun f => show Bool from f (fun i => i.val == 6))) == some true

private def size := "val size : forall ''n. nat let size = ''n"
#guard (show Option Nat from value size [37] [] .nat) == some 37
#guard (show Option Nat from value size [0] [] .nat) == some 0

private def bits := "val bits : vector bit 2 let bits = [| #0; #1; #0; |].[1 .. 3]"
#guard (show Option (List Bool) from (value bits [] [] (Vector.vec Vector.bit 2)).map List.ofFn) == some [true, false]

private def empty := "val empty : vector bool 0 let empty = [| |]"
#guard (show Option (List Bool) from (value empty [] [] (Vector.vec .bool 0)).map List.ofFn) == some []

#guard (closed "val f : forall 'a ''a ''b. vector 'a ((''a + ''b) * ''a) ->
   vector 'a (''a * ''b + ''a * ''a) let f v = v").toOption.isSome
#guard fails "val f : forall ''n. vector bool ''n -> bool let f x = x.[0]" "strict index"
private def atEnd := "val f : bool let f = [|true|].[1]"
private def beyond := "val f : bool let f = [|true|].[2]"
private def reversed := "val f : vector bool 0 let f = [|true|].[1 .. 0]"
#guard fails atEnd "strict index"
#guard fails beyond "strict index"
#guard fails reversed "slice width"
#guard fails "val f : vector bool 1 let f = [|true|].[1 .. 2]" "end bound"
#guard fails "val f : vector bool 2 let f = [|true;false|].[1 .. 2]" "slice width"
#guard fails "val f : vector bool 2 let f = [|true; #0|]" "type mismatch"
#guard fails "val f : vector bool 1 let f = [|true;false|]" "size equality"
#guard fails "val f : bool let f = #1" "type mismatch"
#guard fails "val f : vector bit 2 let f = 0b01" "Num.Numeral"
#guard fails "val f : forall 'a. vector 'a ''a -> 'a let f x = x.[0]" "unbound length"
#guard fails "val f : forall ''a. ''b = 1 => bool let f = true" "unbound length"
#guard fails "val f : forall ''n ''n. bool let f = true" "duplicate"
#guard fails "val f : forall ''n. vector ''n bool let f = true" "kind"
#guard fails "val f : forall 'a ''n. Eq 'a; ''n >= 1 => vector 'a ''n -> 'a let f v = v.[0]" "class"

-- Two bindings from tests/ident_backend/basic_type.lem with explicit signatures.
private def id11 := "val test11 : forall ''a. vector bool ''a -> vector bool ''a
let test11 ( x : vector bool ''a) = x"

private def prefix19 := "val test19 : forall ''a ''b.
    vector bool (''a + (''b + ''a)) -> vector bool ''a
let test19 ( x : vector bool (''a + (''b + ''a)) ) = test11 (x.[ 0 .. ''a])"

private def resultWidth (s : Source.Signature) : Option (Core.NumExpr s.params.sizes.length) :=
  match s.scheme.body with
  | .arr _ r => r.vector?.map Prod.snd
  | _ => none

private def linkedPrefix (callee : String) : Option (List Bool) := do
  let ⟨s, body⟩ ← (closed callee).toOption
  let (t, e) ← (read prefix19).toOption
  if h : s.params.types.length = 0 then
    let σ ← Solver.solve? t.scheme.ranges [(← resultWidth s, ← resultWidth t)]
    let g ← s.scheme.use? (F := F.sum s.scheme.fragment) Core.Hom.right t.scheme.ranges
      (fun i => Fin.elim0 (Fin.cast h i)) σ
    let gs : Source.Globals _ t := fun p => if Elaboration.components p == ["test11"] then some g else none
    let c ← (Source.check gs 64 e).toOption
    let N := (s.scheme.definitions Core.Hom.left Core.Hom.right body).extend M
    let fn ← observe Core.Hom.left N t c.term [2, 3] [] (.arr (Vector.vec .bool 7) (Vector.vec .bool 2))
    return List.ofFn (fn (fun i => i.val == 0))
  else none

#guard linkedPrefix id11 == some [true, false]
-- The chosen concrete sample satisfies this range, but the caller does not guarantee it.
#guard (linkedPrefix (id11.replace "''a." "''a. ''a >= 1 =>")).isNone

private def affine : Core.NumExpr 1 := .add (.mul (.lit 2) (.var 0)) (.lit 1)
private def target : Core.NumExpr 1 := .add (.lit 3) (.mul (.var 0) (.lit 4))

#guard ((Solver.solve? [] [(affine, target)]).map (fun σ => (σ 0).eval fun _ => 9)) == some 19
#guard (Solver.solve? (k := 0) [] [(affine, .lit 8)]).isNone
#guard (Solver.solve? (k := 0) [] [(affine, .lit 7), (.var 0, .lit 4)]).isNone
#guard (Solver.solve? (l := 2) (k := 0) [] [(.var 0, .lit 7)]).isNone
#guard (Solver.solve? (l := 1) (k := 0) [] [(.mul (.var 0) (.var 0), .lit 4)]).isNone
#guard (Solver.solve? (l := 1) (k := 0) [] [(.mul (.var 0) (.var 0), .lit 4), (.var 0, .lit 2)]).isSome

namespace Combined
open Solver

private def i : Core.NumExpr 3 := .var 0
private def n : Core.NumExpr 3 := .var 1
private def w : Core.NumExpr 3 := .var 2
private def double (a : Core.NumExpr 3) := Core.NumExpr.mul (.lit 2) a
private def splitWith (tail : Core.NumExpr 3) : List (Constraint 3) :=
  [.eq (double w) (.add (double i) tail), .le (.lit 1) n]
private def ranges := splitWith (double n)

#guard (remainder? ranges (.add i (.lit 1)) w).map (·.scale) == some 2
#guard (remainder? ranges (.add i (.lit 1)) w true).isNone
#guard (remainder? ranges (.add i (.lit 1)) w false 1).isNone
#guard ((width? ranges i w).map fun s => s.eval (fun j => [2,3,5].get j)) == some 3
#guard (width? ranges i w (some (.lit 3))).isNone
-- The width would be half of n. Dropping a fractional coefficient
-- must fail the check of the original equation.
#guard (width? (splitWith n) i w).isNone
#guard !(proves ranges (.le w i))
#guard !(proves [.le w i, .le i w] (.le (.add i (.lit 1)) w))
#guard proves [.le (.add (.mul i n) (.lit 1)) w] (.le (double (.add (.mul i n) (.lit 1))) (double w))

set_option maxRecDepth 6000 in
example : Satisfies ranges (fun j => [2,3,5].get j) ∧ Entails ranges (.le (.add i (.lit 1)) w) :=
  ⟨by decide +kernel, sound (by decide +kernel)⟩

end Combined

namespace Stride
open Solver

private def s : Core.NumExpr 4 := .var 0
private def w : Core.NumExpr 4 := .var 1
private def i : Core.NumExpr 4 := .var 2
private def j : Core.NumExpr 4 := .var 3
private def ranges : List (Constraint 4) := [.le (.add i (.lit 1)) w, .le (.add j (.lit 1)) s]
private def bound : Constraint 4 := .le (.add (.add (.mul s i) j) (.lit 1)) (.mul s w)

set_option maxRecDepth 9000 in
example : Satisfies ranges (fun p => [2,3,2,1].get p) ∧ Entails ranges bound :=
  ⟨by decide +kernel, sound (by decide +kernel)⟩

-- Either missing range admits bad indices. Multiplying by a possibly
-- zero stride preserves a weak bound but cannot make it strict.
#guard !(proves (ranges.take 1) bound)
#guard !(proves (ranges.drop 1) bound)
#guard proves (ranges.take 1) (.le (.mul s (.add i (.lit 1))) (.mul s w))
#guard !(proves (ranges.take 1) (.le (.add (.mul s i) (.lit 1)) (.mul s w)))
#guard !(proves [.le (.mul s i) (.mul s w)] (.le i w))
#guard (width? [.eq w (.add i j)] (.mul s i) (.mul s w)).any fun q =>
  proves [] (.eq q (.mul s j))

-- Require an exact product and a positive divisor, even when the
-- total is zero. A caller equation can name a distributed product.
#guard (factor? [] s (.mul s w)).isNone
#guard (factor? ranges s (.lit 0)).any fun q => proves [] (.eq q (.lit 0))
#guard (factor? ranges (.mul (.lit 2) s) (.mul s w)).isNone
#guard (factor? ranges s (.add (.mul s w) (.lit 1))).isNone
#guard (factor? [] (.add s (.lit 1)) (.mul (.add s (.lit 1)) (.add w i))).any fun q =>
  proves [] (.eq q (.add w i))

set_option maxRecDepth 9000 in
example : ∃ q, factor? [.eq j (.add (.mul s w) w)] (.add s (.lit 1)) j = some q ∧
    Entails [] (.eq q w) := by
  have h : (factor? [.eq j (.add (.mul s w) w)] (.add s (.lit 1)) j).any (fun q => proves [] (.eq q w)) :=
    by decide +kernel
  obtain ⟨q, e, same⟩ := (Option.any_eq_true _ _).mp h
  exact ⟨q, e, sound same⟩

end Stride

-- Ordinary Core identities can also be instantiated at open sizes.
private def cond : Global F 0 ([] : List (Constraint 1)) :=
  Global.ofEntry ⟨_, .inl Core.Data.Sym.cond⟩ (fun _ => .vector .bit (.var 0))

#guard let a := Vector.vec Vector.bit 8
  (cond.atSize (fun _ => 8) (by simp [Satisfies])).val.type == .arr .bool (.arr a (.arr a a))

private def vecs : Pattern.Includes M (Vector.model Core.TypeModel.unit) := ⟨Core.Hom.right, rfl⟩

#guard ((Vector.info? vecs (Vector.vec (.bool : Core.Ty 0) 3)).map (·.width)) == some 3
#guard (Vector.info? vecs (.named ⟨["Other"], "vector", 1, 1⟩ (fun _ => 3)
  (fun _ => (.bool : Core.Ty 0)))).isNone

private def middle := "val f : vector bool 1 let f = [|true;false;true|].[1 .. 2]"
private def endEmpty := "val f : vector bool 0 let f = [|true;false;true|].[3 .. 3]"
#guard (show Option (List Bool) from (value middle [] [] (Vector.vec .bool 1)).map List.ofFn) == some [false]
#guard (show Option (List Bool) from (value endEmpty [] [] (Vector.vec .bool 0)).map List.ofFn) == some []

-- Recheck the entire substituted term, including the higher-order type
-- and the three bit constructors. The middle segment may be empty.
private def via := "val via : forall ''n.
  vector bool (''n + 2) -> (vector bool ''n -> bool) -> vector bit 3
let via [| [|x|] middle [|y|] |] f =
  [| if x then #1 else #0; if f middle then #1 else #0; if y then #1 else #0 |]"

private def roundTrip (canonical : Bool) (w : Nat) : Option (List Bool) := do
  let ⟨s, e⟩ ← (closed via).toOption
  let ⟨sch, t⟩ ← s.scheme.body? Core.Hom.left Core.Hom.right e (fun _ => w)
  let raw := Vector.Church.Inline.closed Vector.Church.data.withVectors t
  let program := raw.map (Core.Hom.left (G := Core.Lists.fragment))
  let program :=
    if canonical then .app (Vector.Church.normalize Core.Hom.left Core.Hom.right sch.body) program
    else program
  let vec := fun k => Vector.Church.code .bool k
  let ty := Core.Ty.arr (vec (w+2)) (.arr (.arr (vec w) .bool) (vec 3))
  let term ← program.erase.check Fin.elim0 ty
  letI := Core.TypeModel.unit
  let δ : Core.TyEnv sch.arity := fun _ => ⟨Unit, ()⟩
  let f := term.value (Core.Data.model.sum Core.Lists.model) δ
  let xs := Vector.Church.encode .bool (w+2) δ (fun i => i.val == 0 || i.val == 2)
  let predicate := fun v => (show List Bool from List.ofFn (Vector.Church.decode .bool w δ v)).contains true
  return List.ofFn (Vector.Church.decode .bool 3 δ (f xs predicate))

#guard [false, true].all fun canonical => [0, 1, 2, 4].map (roundTrip canonical) ==
  [some [true, false, false], some [true, false, true], some [true, true, false], some [true, true, false]]

/-- Exact inputs and expected acceptance by the pinned identity backend.
Lean's observed acceptance is reported separately for the differential replay. -/
public def referenceCases : List (String × String × Bool × Bool) :=
  let single := fun name src accepts => (name, src, accepts, (closed src).toOption.isSome)
  [single "head" hd true, single "nth" nth false, single "cut" sectionOf false,
   single "pick" pick false, single "size" size true, single "bits" bits true,
   single "empty" empty true, single "middle" middle true, single "endEmpty" endEmpty true,
   single "atEnd" atEnd true, single "beyond" beyond false, single "reversed" reversed false,
   single "test11" id11 true, ("test19", id11 ++ "\n" ++ prefix19, false, (linkedPrefix id11).isSome)]

end Silmaril.Logic.Lem.Numeric.Tests
