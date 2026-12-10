module

import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Thms
import Silmaril.Logic.Lem.Numeric.Shallow.Defs
meta import Silmaril.Logic.Lem.Numeric.Shallow.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Numeric ranges, unannotated slices and family calls through the default Lem linker -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Standard.Tests
open Elaboration (Check Claim)

private def direct := "
val pick : forall 'a ''i ''n ''w. ''w = ''i + ''n, ''n >= 1 =>
  vector 'a ''w -> vector bool ''i -> 'a
let pick xs pos = xs.[''i]"

private def sliced := direct.replace "xs.[''i]" "let part = xs.[''i .. ''w] in part.[0]"

private def callee := "
val offset : forall 'a ''i ''n. ''n >= 1 => vector 'a (''i + ''n) -> vector bool ''i -> 'a
let offset xs pos = xs.[''i]"

private def caller := direct.replace "xs.[''i]" "offset xs pos"

private def checks := "
assert first : pick [|false;true|] ([||] : vector bool 0)
assert second : pick [|false;true|] [|false|]
assert other : pick [|true;false;true|] [|false;true|]"

private def scaled := "
val pick : forall 'a ''i ''n. ''n >= ''i + 1 =>
  vector 'a (2 * ''n) -> vector bool ''i -> 'a
let pick xs pos = xs.[2 * ''i + 1]
assert fourth : pick [|false;true;false;true|] [|false|]"

private def nonempty := "
val pick : forall 'a ''w ''n. ''w >= ''n, ''n >= 1 => vector 'a ''w -> vector bool ''n -> 'a
let pick xs pos = xs.[0]
assert first : pick [|true;false|] [|false|]"

-- Both orientations of the derived width equality are needed to reuse
-- the same sized constructor at the result type.
private def nominal := "
type packet ''i 'a = Packet of vector 'a ''i
val forward : forall 'a ''i ''j ''k. ''i = ''j, ''j = ''k => packet ''i 'a -> packet ''k 'a
let forward p = p
let view (p : packet 1 bool) = match p with Packet xs -> xs.[0] end
assert value : view (forward (Packet [|true|]))"

-- The row count has no independent argument. The callee must recover
-- it from the total width and the stride, even at a symbolic call.
private def stride := "
val pick : forall 'a ''s ''w ''i ''j. ''w >= ''i + 1, ''s >= ''j + 1 =>
  vector 'a (''s * ''w) -> vector bool ''s -> vector bool ''i -> vector bool ''j -> 'a
let pick xs stride row col = xs.[''s * ''i + ''j]"

private def byRow := stride.replace "xs.[''s * ''i + ''j]"
  "let part = xs.[''s * ''i .. ''s * (''i + 1)] in part.[''j]"

private def strideChecks := "
assert last : pick [|false;false;false;true|] [|true;true|] [|true|] [|true|]
assert before : pick [|false;false;false;true|] [|true;true|] [|true|] ([||] : vector bool 0)"

private def strideCall := "
val pick : forall 'a ''s ''w ''i ''j ''t. ''t = ''w * ''s, ''w >= ''i + 1, ''s >= ''j + 1 =>
  vector 'a ''t -> vector bool ''s -> vector bool ''i -> vector bool ''j -> 'a
let pick xs stride row col = access xs stride row col"

-- Infer the width of the local slice from the scaled equation. Then
-- specialize the nominal constructor at precisely that width.
private def packed := "
type packet ''n 'a = Packet of vector 'a ''n
val pack : forall 'a ''s ''w ''i ''n. ''w = ''i + ''n =>
  vector 'a (''s * ''w) -> vector bool ''s -> vector bool ''i -> packet (''s * ''n) 'a
let pack xs stride row = let tail = xs.[''s * ''i .. ''s * ''w] in Packet tail
let view (p : packet 2 bool) = match p with Packet xs -> xs.[0] end
assert third : view (pack [|false;false;true;false|] [|true;true|] [|true|])"

private def rowCount := "
val count : forall ''s ''n. vector bool ''s -> vector bool (''s * ''n) -> nat
let count stride xs = ''n"

private def zeroProduct := rowCount ++ "
let ambiguous = count ([||] : vector bool 0) ([||] : vector bool 0)"

private def cases : List (String × String × Bool × Except String (List Bool)) :=
  let values := [false, true, true]
  [("nonempty", nonempty, true, .ok [true]),
   ("nominalEquality", nominal, true, .ok [true]),
   ("weakNominal", nominal.replace "''i = ''j" "''i >= ''j", false, .error "size equality"),
   ("sumIndex", direct ++ checks, false, .ok values),
   ("sumSlice", sliced ++ checks, false, .ok values),
   ("sumCall", callee ++ caller ++ checks, false, .ok values),
   ("scaledIndex", scaled, false, .ok [true]),
   ("weakSum", direct.replace "''n >= 1" "''n >= 0", false, .error "strict index"),
   ("looseSum", sliced.replace "''w = ''i + ''n" "''w >= ''i + ''n", false, .error "slice width"),
   ("weakCall", callee ++ caller.replace "''n >= 1" "''n >= 0", false, .error "instance constraints"),
   ("scaledEnd", scaled.replace "2 * ''i + 1" "2 * ''i + 2", false, .error "strict index")]

private def products : List (String × String × Except String (List Bool)) :=
  [("strideIndex", stride ++ strideChecks, .ok [true, false]),
   ("strideSlice", byRow ++ strideChecks, .ok [true, false]),
   ("strideCall", stride.replace "pick" "access" ++ strideCall ++ strideChecks, .ok [true, false]),
   ("packedSuffix", packed, .ok [true]),
   ("weakRow", byRow.replace "''w >= ''i + 1" "''w >= ''i", .error "end bound"),
   ("weakColumn", stride.replace "''s >= ''j + 1" "''s >= ''j", .error "strict index"),
   ("partialRow", stride ++ strideChecks.replace "false;false;false;true" "false;false;true",
     .error "numeric instance"),
   ("zeroProduct", zeroProduct, .error "numeric instance")]

private def run (t : Surface.Target) (s : String) : Check (List Bool) :=
  (Standard.linkSources t [("demo.lem", s)]).map fun d => d.development.claims.map Claim.run

private def agrees (t : Surface.Target) (src : String) (expected : Except String (List Bool)) : Bool :=
  match run t src, expected with
  | .ok xs, .ok ys => xs == ys
  | .error d, .error reason => d.message.contains reason
  | _, _ => false

#guard [Surface.Target.hol, .isabelle].all fun t =>
  cases.all (fun (_, src, _, expected) => agrees t src expected) &&
  products.all (fun (_, src, expected) => agrees t src expected)

/-- Pinned identity-backend expectations and actual Standard acceptance. -/
public def referenceCases : List (String × String × Bool × Bool) :=
  cases.map fun (name, src, upstream, _) => (name, src, upstream, (run .hol src).isOk)

/-- The pin aborts during normalization on these inputs before it gives a decision. -/
public def productCases : List (String × String × Bool) :=
  products.map fun (name, src, _) => (name, src, (run .hol src).isOk)

private def continued (t : Surface.Target) (decl use : String) : Check (List Bool) :=
  (Standard.linkSources t [("lib.lem", decl)]).bind fun lib =>
    let client := "open import Lib\n" ++ use
    (Standard.linkAfter lib [("client.lem", client)]).map fun d => d.development.claims.map Claim.run

-- The hidden arguments are a difference and a quotient in the caller's scope.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  (continued t callee (caller ++ checks)).toOption == some [false, true, true] &&
  (continued t (byRow.replace "pick" "access") (strideCall ++ strideChecks)).toOption == some [true, false]

-- At stride zero the same erased input types admit distinct explicit
-- assignments. The returned count makes the ambiguity observable.
private def explicitZero (t : Surface.Target) : Bool := Id.run do
  let .ok d := Standard.linkSources t [("rows.lem", rowCount)] | return false
  let path : Surface.Path := ⟨⟨default, "Rows"⟩, [⟨default, "count"⟩]⟩
  let v : Core.Ty 0 := Vector.vec .bool 0
  let h := d.development.files.extension.types_eq.trans d.prepared.vectors.symm
  let get := fun (n : Nat) => do
    let u ← (d.specialize path [0, n] [] (.arr v (.arr v .nat))).toOption
    let f := @Core.Term.value _ (Vector.types d.prepared.types) _ _ (d.development.world.runtimeAt h)
      u.term Fin.elim0
    return (show Nat from f Fin.elim0 Fin.elim0)
  return get 0 == some 0 && get 5 == some 5

#guard [Surface.Target.hol, .isabelle].all explicitZero

-- A lookup of the whole family must check unused size slots and
-- original ranges, even when the erased type is the same.
private def projections (t : Surface.Target) : Bool := Id.run do
  let code := "val count [`sizeOf`] : forall ''n. ''n >= 1 => nat
let count = ''n"
  let .ok d := Standard.linkSources t [("sizes.lem", code)] | return false
  let .ok b := Standard.linkAfter d [("alias.lem", "include import Sizes let extra = true")] | return false
  let p : FamilyProfile := ⟨0, 1, ⟨[.le (.lit 1) (.var 0)], .nat⟩⟩
  let get := Shallow.family? b.development ["Alias", "sizeOf"]
  let some v := get p | return false
  let f := fun (n : Nat) => v.apply (fun _ => n + 1) (by simp [p, Satisfies, Constraint.holds, Core.NumExpr.eval]) Fin.elim0
  return v.key == ["Sizes","count"] && (show Nat from f 0) == 1 && (show Nat from f 6) == 7 &&
    (get ⟨0, 1, ⟨[], .nat⟩⟩).isNone && (get ⟨0, 0, ⟨[], .nat⟩⟩).isNone &&
    (Shallow.family? b.development ["Alias","extra"] p).isNone

#guard [Surface.Target.hol, .isabelle].all projections

end Silmaril.Logic.Lem.Numeric.Adapter.Standard.Tests
