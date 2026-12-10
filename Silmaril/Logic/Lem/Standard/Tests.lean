module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Complete Lem developments on the shared runtime -/

namespace Silmaril.Logic.Lem.Standard.Tests
open Elaboration (Check Sources Claim)

private def run (target : Surface.Target) (ss : Sources) : Check (List Bool) :=
  (linkSources target ss).map fun d => d.development.claims.map Claim.run

private def library : Sources := [
  ("string.lem", "val stringLength : string -> nat"),
  ("num.lem", "val natLess : nat -> nat -> bool"),
  ("sequence.lem", "
    let id x = x
    val all : list bool -> bool
    let rec all [] = true and all (x :: xs) = if x then all xs else false
    assert start : all []")]

private def client : Sources := [("check.lem", "
  open import Sequence String Num
  let longer x y = natLess (stringLength y) (stringLength x)
  val order : string * string -> bool
  let order (x,y) = id (longer x y)
  let yes = order (\"é\", \"a\")
  let no = order (\"a\", \"é\")
  assert present : exists (b IN {no; yes}). b
  assert every : all [yes; no]
  assert first : match [yes; no] with [] -> false | b :: _ -> b end")]

private def resume (t : Surface.Target) : Check (List Bool) :=
  (linkSources t library).bind fun d =>
    (linkAfter d client).map fun b => b.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t (client ++ library)).toOption == some [true, true, false, true] &&
    (resume t).toOption == some [true, true, false, true]

private def rejects (name src problem : String) : Bool :=
  let file := name ++ ".lem"
  match run .hol [(file, src)] with
  | .ok _ => false
  | .error e => (Surface.parseFileNamed file src).isOk &&
      e.span.start.file == file && e.message.contains problem

#guard rejects "string" "val stringLength : string -> bool" "no matching external"
#guard rejects "bool" "val not : bool -> bool let not x = x" "incorrect Bool"
#guard rejects "bad" "let x = if false then #'\\256' else #'a'" "outside byte"
#guard rejects "bad" "assert p : exists (b IN [true]). b" "IN"
#guard rejects "bad" "val f : list bool -> bool
  let rec f [] = true and f (x :: xs) = f [x]" "decrease"

private def types : Sources := [("types.lem", "
  type tag = | A | B of bool
  type row = <| name : string; flags : vector bool 2; label : tag |>
  let empty = <| label = A; flags = [|true;false|]; name = \"ok\" |>
  val wrap : bool -> tag
  let wrap b = B b")]

private def instances : Sources := [("instances.lem", "
  class (Test 'a) val accept : 'a -> bool end
  instance (Test bool) let accept x = match x with true -> true | false -> false end end
  val keep : forall 'a. Test 'a => 'a -> bool
  let keep x = accept x")]

private def relations : Sources := [("relations.lem", "
  indreln [P : bool -> bool -> bool witness type W; check chk;
    answers : input -> output -> list W; first : input -> output -> option]
    pos : forall x. x ==> P x x")]

private def rows : Sources := [("rows.lem", "
  open import Types Instances Relations
  let inline ident x = x
  declare hol target_rep function ident = `I`
  declare isabelle target_rep function ident = `id`
  let r = <| empty with label = B true |>
  val flag : tag -> bool
  let flag s = match s with A -> false | B b -> b end
  let (left, right) = (r.flags.[0], r.flags.[1])
  assert p : keep (ident (flag r.label))
  assert q : P left right
  assert s : exists (B x MEM [empty.label; r.label]). x
  assert t : match r.flags with [|x;y|] -> x end
  let v = pos_witness true
  let found = chk v
  let xs = answers true
  assert w : exists ((x, _) MEM xs). x")]

private def mixed := rows ++ instances ++ relations ++ types
private def stepwise (t : Surface.Target) : Check (List Bool) :=
  (Elaboration.parseSources mixed).bind fun fs => (prepare t fs).bind fun p =>
    (p.start instances).bind fun a => (linkAfter a types).bind fun b =>
      (linkAfter b relations).bind fun c => (linkAfter c rows).map fun d =>
        d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t mixed).toOption == some [true, false, true, true, true] &&
    (stepwise t).toOption == some [true, false, true, true, true]

-- Adding a previously unknown carrier would change the interpretation of old terms.
#guard !((linkSources .hol instances).bind fun d => linkAfter d types).isOk

private def neg (rep : String) :=
  "val not : bool -> bool let not x = if x then false else true
   declare hol target_rep function not " ++ rep

#guard rejects "bool" (neg "x = x") "equation"
#guard rejects "bool" (neg "= `I`") "equation"
#guard rejects "bool" (neg "x = `~` bad") "unbound"
#guard rejects "bool" (neg "x = `~` x declare hol target_rep function not x = x") "duplicate"
#guard match linkSources .hol [("bool.lem", neg "x = `~` x assert p : not false")] with
  | .error _ => false
  | .ok d => d.foreignSites.isEmpty && d.development.claims.map Claim.run == [true]

#guard rejects "bad" "type t = | A | B let i x = x assert p : i (match A with B -> true end)" "coverage"
#guard rejects "bad" "class (Test 'a) val accept : 'a -> bool end assert p : accept true" "dictionary"
#guard rejects "bad" "let i x = x assert p : i [|false|].[1]" "outside vector"
#guard rejects "bad" "indreln [P : nat -> bool] c : forall x. P x ==> P x" "decreasing"
#guard !(run .hol [("num.lem", "type int = | Forged")]).isOk

#guard rejects "num" "type int = bool" "invalid library type"
#guard rejects "bad" "type mysterious" "opaque"
#guard rejects "bool" (neg "x = `uninterpreted` x") "backend"

private def lengthRep (body : String) :=
  "val stringLength : string -> nat declare hol target_rep function stringLength " ++ body

#guard match linkSources .hol [("string.lem", lengthRep "= `STRLEN`")] with
  | .error _ => false
  | .ok d => d.foreignSites.length == 1
#guard rejects "string" (lengthRep "x = `STRLEN` x x") "backend"
#guard rejects "string" (lengthRep "= `STRLEN` declare hol target_rep function stringLength = `I`") "duplicate"

private def consSource := "
  val (::) : forall 'a. 'a -> list 'a -> list 'a
  declare ascii_rep function (::) = `cons`
  declare hol target_rep function cons = infix `::`
  declare isabelle target_rep function cons = infix `#`"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (linkSources t [("list.lem", consSource), ("use.lem", "import List
    assert yes : exists (x MEM (List.cons true [false])). x")]).toOption.any fun d =>
      d.foreignSites.length == 1 && d.development.claims.map Claim.run == [true]

#guard rejects "list" (consSource.replace "infix `::`" "infix `#`") "unexpected list"
#guard rejects "list" "let reverse (x : bool) = x
  declare hol target_rep function reverse = `REVERSE`" "pinned scheme"

private def family : Sources := [("families.lem", "
  type seq ''w 'a = vector 'a ''w
  type packet ''n 'a = | Pack of seq ''n 'a
  val pack : forall ''w 'a. seq ''w 'a -> packet ''w 'a
  let pack x = Pack x
  val first : forall 'a ''n. ''n >= 1 => vector 'a ''n -> 'a
  let first v = v.[0]
  val size [`count`] : forall ''n. ''n >= 1 => nat
  let size = ''n")]

private def use : Sources := [("use.lem", "
  include import Families
  let p = pack [|true; false|]
  let q = pack [|false; true; true|]
  let id x = x
  assert yes : id (match p with Pack v -> first v end)
  assert no : match q with Pack v -> first v end")]

-- A sized constructor and a sized source function are families, with no
-- ordinary entry at a placeholder size. The alias travels through a re-export.
private def imports (t : Surface.Target) : Bool :=
  match (linkSources t family).bind fun d => linkAfter d use with
  | .error _ => false
  | .ok d =>
    let w := d.development.world
    let count := fun (k : Nat) =>
      (d.specialize ⟨⟨default, "Use"⟩, [⟨default, "count"⟩]⟩ [k] [] .nat).toOption.map fun b =>
        (show Nat from @Core.Term.value 0 w.types w.frag .nat w.runtime b.term Fin.elim0)
    d.development.claims.map Claim.run == [true, false] &&
      ["Pack", "pack"].all (fun x =>
        (w.lookup ["Families", x]).isNone && (w.familyAt ["Families", x]).isSome) &&
      count 3 == some 3 && count 7 == some 7 && (count 0).isNone

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t (use ++ family)).toOption == some [true, false] && imports t

#guard rejects "bad" "class (C 'a) val f : 'a -> bool end
  val g : forall ''n. ((bool -> bool) * bool) -> bool -> bool
  let g x y = f x y" "overload"
#guard (run .hol [("shadow.lem", "class (C 'a) val f : 'a -> bool end
  let echo (f : vector bool ''n) = f
  assert ok : (echo [|true|]).[0]")]).toOption == some [true]
#guard !(run .hol (family ++ [("bad.lem", "open import Families
  let id x = x assert p : id (first ([||] : vector bool 0))")])).isOk

private def num : Sources := [("num.lem", "
  class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
  val natFromNumeral : numeral -> nat
  declare hol target_rep function natFromNumeral x = (``x : nat)
  declare isabelle target_rep function natFromNumeral x = (``x : nat)
  instance (Numeral nat) let fromNumeral n = natFromNumeral n end
  val natLess : nat -> nat -> bool")]

private def action : Sources := [("action.lem", "
  open import Num
  type entry = <| value : nat |>
  module L = struct
    type t 'a = list 'a
    val return : forall 'a. 'a -> t 'a
    let return x = [x]
    val bind : forall 'a 'b. t 'a -> ('a -> t 'b) -> t 'b
    let bind xs f = [y | forall (x MEM xs) (y MEM f x) | true]
  end
  let record = <| value = 7 |>
  val choices : L.t bool
  let choices = do L x <- L.return record; in L.return (natLess 3 x.value) end
  assert chosen : exists (b MEM choices). b
  assert over : natLess 7 record.value")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (linkSources t (action ++ num)).toOption.any fun d =>
    d.development.claims.map Claim.run == [true, false] && d.foreignSites.length == 1

#guard !(run .hol [("client.lem", "val n : nat let n = 3")]).isOk
#guard !(run .hol (num ++ [("client.lem", "open import Num assert ok : (3 : bool)")])).isOk
#guard !(run .hol [("num.lem", "val natFromNumeral : numeral -> nat
  declare hol target_rep function natFromNumeral x = (``x : bool)")]).isOk

-- Count bytes with a scalar, divide through the Num catalogue and
-- compare signed words. Isabelle supplies the greater-than body in source.
private def arithmetic : Sources := [
  ("test.lem", "open import Num String
    let a = stringLength \"abcdef\"
    let b = stringLength \"é\"
    assert yes : int64Greater (int64FromNat (natDiv a b)) (int64FromNat b)
    assert no : int64Greater (int64FromNat b) (int64FromNat (natDiv a b))"),
  ("string.lem", "val stringLength : string -> nat"),
  ("num.lem", "type int64
    val natDiv : nat -> nat -> nat
    val int64FromNat : nat -> int64
    val int64Less : int64 -> int64 -> bool
    val int64Greater : int64 -> int64 -> bool
    let inline {isabelle} int64Greater x y = int64Less y x")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t arithmetic).toOption == some [true, false]

#guard rejects "num" "val natDiv : bool -> bool let natDiv x = x" "duplicate active"
#guard rejects "num" "type int32 val int32FromNat : nat -> bool" "numeric specification"

-- Only the owning module can bring a protected opaque type into scope.
private def protectedTypes : Sources := [
  ("store.lem", "import Num Map
    type table = Map.map Num.int32 Num.int64
    type store = | Contents of table
    val read : store -> table
    let read box = match box with Contents m -> m end"),
  ("map.lem", "type map 'k 'v"),
  ("num.lem", "type int32 type int64")]

#guard [Surface.Target.hol, .isabelle].all fun t => (run t protectedTypes).isOk
#guard !(run .hol [("map.lem", "type map 'k")]).isOk
#guard !(run .hol [("other.lem", "type int32")]).isOk
#guard !(run .hol [("num.lem", "type int64 = bool")]).isOk

private def ordering := "type ordering = LT | EQ | GT
  declare hol target_rep type ordering = `ordering`
  declare hol target_rep function LT = `LESS`
  assert p : match LT with LT -> true | EQ -> false | GT -> false end"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t [("basic_classes.lem", ordering)]).toOption == some [true]
#guard rejects "basic_classes" (ordering.replace "`LESS`" "`EQUAL`") "constructor"
#guard rejects "string" (lengthRep "= `LESS`") "constructor"

end Silmaril.Logic.Lem.Standard.Tests
