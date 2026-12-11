module

import Silmaril.Logic.Lem.ToIsabelle.Basic.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import Silmaril.Logic.Lem.Library.Numbers.Fields.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Complete Lem developments on the shared runtime -/

namespace Silmaril.Logic.Lem.Standard.Tests
open Elaboration (Check Sources Claim)

private def run (target : Surface.Target) (ss : Sources) : Check (List Bool) :=
  (linkSources target ss).map fun d => d.development.claims.map Claim.run

namespace Inactive

private def inactive := "val f [`alt`] : bool -> bool let {coq} f x = x"

private def checked (t : Surface.Target) : Bool := Id.run do
  let ss := [("a.lem", "module M = struct " ++ inactive ++
    " module N = struct let f = true end end")]
  let .ok d := linkSources t ss | return false
  let .ok b := linkAfter d [("b.lem", "include import A assert nested : M.N.f")] | return false
  let ns := Elaboration.publicNames b.development.exports
  let k := ["A", "M", "f"]
  return b.development.claims.map Claim.run == [true] &&
    ((ns.resolve default ["B", "M", "alt"]).toOption.map Subtype.val) == some k &&
    decide (ns.unavailableAt k = some ⟨[], .arr .bool .bool⟩) && b.development.world.vacant k &&
    !(linkAfter b [("c.lem", "open import B assert bad : M.alt true")]).isOk

#guard checked .hol && checked .isabelle

private def selectedLater (t : Surface.Target) (decl : String) : Bool :=
  (run t [("m.lem", inactive ++ " " ++ decl ++ " assert ok : alt true")]).toOption == some [true]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ["let f a = a", "let alt a = a",
    "declare ascii_rep function alt = `later` let later a = a"].all (selectedLater t)

private def rejects (t : Surface.Target) (message text : String) : Bool :=
  match linkSources t [("m.lem", text)] with
  | .error e => e.message.contains message
  | .ok _ => false

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ["val f : bool", "val f : bool let {coq} g = true",
    "val f : bool module M = struct let {coq} f = true end",
    "val f : bool let {} f = true"].all (rejects t "no active definition") &&
  rejects t "unknown type" "val f : absent let {coq} f = true" &&
  rejects t "publication" "val f [`a.b`] : bool let {coq} f = true" &&
  rejects t "publication" ("let alt = true " ++ inactive) &&
  rejects t "unavailable" (inactive ++ " assert use : alt true") &&
  rejects t "no preceding" (inactive ++ " assert early : f true let f a = a")

private def printer := "val f [`alt`] : bool
  declare coq target_rep function f = `XXXX`"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t [("m.lem", printer ++ " let {hol;isabelle} alt = true assert ok : f")]).toOption == some [true] &&
  rejects t "unavailable" (printer ++ " assert bad : alt") &&
  [printer.replace "function f" "function g", printer.replace "function f" "function M.f",
    printer.replace "`XXXX`" "", printer.replace "`XXXX`" "` `",
    printer ++ " declare coq target_rep function f = `other`"].all (rejects t "no active definition") &&
  !(linkSources t [("m.lem", printer.replace "coq" (if t == .hol then "hol" else "isabelle"))]).isOk

end Inactive

namespace Records

-- The first operand leaves the type of the second undetermined.
-- Both the ordinary and qualified head need the later selector's type.
private def operands := "
type data = <| enabled : bool; payload : list bool |>
class (Tag 'a) val tag : 'a -> bool end
instance (Tag bool) let tag b = b end
val ordinary : forall 'a. bool -> 'a -> bool
let ordinary b x = b
val qualified : forall 'a 'b. Tag 'a => 'a -> 'b -> bool
let qualified b x = tag b
val run : data -> bool
let run r = FN r.enabled r.payload
assert yes : run <| enabled = true; payload = [] |>
assert no : run <| enabled = false; payload = [] |>"

#guard [Surface.Target.hol, .isabelle].all fun t => ["ordinary", "qualified"].all fun fn =>
  let src := operands.replace "FN" fn
  let check := fun text => run t [("sample.lem", text)]
  (check src).toOption == some [true, false] &&
    !(check (src.replace "r.payload" "r.unknown")).isOk &&
    !(check (src.replace "r.enabled" "r.payload")).isOk

private def moduleText := "type box 'a = <| item : 'a; saved : bool |>
type event = <| payload : box bool; flag : bool |>"

private def files (s : String) : Sources :=
  [("client.lem", "import Row module Q = Row " ++ s), ("row.lem", moduleText)]

private def body := "
let pack x b = <| Q.item = x; Q.saved = b |>
let get r = (r).Q.item
let save r = <| r with Q.saved = true |>
let make x b =
  let inner = <| Q.item = x; Q.saved = b |> in
  <| Q.payload = inner; Q.flag = b |>
let select r = r.Q.payload.Q.item
let both r s = (r.Q.item,s.Q.item)
let masked r = if (fun r -> r.Q.flag) (make true true) then r.Q.saved else false
let a = pack true false
let b = save a
assert before : a.Q.saved
assert after : masked b
assert kept : get b
assert chosen : select (make true false)
"

private def test (t : Surface.Target) := (linkSources t (files body)).map fun d =>
  (d.development.claims.map Claim.run,
    ["pack", "get", "save", "make", "select", "both", "masked"].map fun x =>
      (d.development.world.lookup ["Client", x]).map (·.1.arity))

-- The same label in `both` has two independent instances. The intermediate
-- box in `make` must specialize to the nominal payload in the result.
private def expected := some ([false, true, true, true], [1, 1, 1, 0, 0, 2, 1].map some)

#guard (test .hol).toOption == expected
#guard (test .isabelle).toOption == expected

private def accepts (s : String) := (linkSources .isabelle (files s)).isOk

#guard !accepts "let bad x = x.item"
#guard !accepts "let bad (x : bool) = x.Q.item"
#guard !accepts "let bad x = (x.Q.item, x.Q.flag)"
#guard !accepts "let bad x x = x.Q.item"
#guard !accepts "let bad x = <| Q.item = x |>"
#guard !accepts "let bad r = <| r with Q.saved = true; Q.saved = false |>"
#guard !accepts "let bad r = <| r with Q.saved = (true,false) |>"
#guard !accepts "let bad r = <| r with Q.item = r |>"
#guard !accepts "type sized ''n = <| mode : bool |> let bad r = r.mode"

end Records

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
  let g x y = f x y" "no instance"
#guard (run .hol [("shadow.lem", "class (C 'a) val f : 'a -> bool end
  let echo (f : vector bool ''n) = f
  assert ok : (echo [|true|]).[0]")]).toOption == some [true]
#guard !(run .hol (family ++ [("bad.lem", "open import Families
  let id x = x assert p : id (first ([||] : vector bool 0))")])).isOk

-- The two aliases reverse the type slots. The val precedes the shadowing
-- open, and both assignments erase to the very same closed function type.
private def frozen : Sources := [("offset.lem", "
  module A = struct
    type slot ''i 'tag ''n 'x = 'tag -> vector 'x (''i + ''n) -> 'x
  end
  module B = struct
    type slot ''i 'tag ''n 'x = 'x -> vector 'tag (''i + ''n) -> 'tag
  end
  open A
  val atIndex [`get`] : forall 'x ''i 'tag ''n. ''n >= 1 => slot ''i 'tag ''n 'x
  open B
  let atIndex label v = v.[''i]")]

private def readFrozen (t : Surface.Target) : Check Bool := do
  let more := [("copy.lem", "include import Offset let flags = [|true; false|]")]
  (linkSources t frozen).bind fun d => (linkAfter d more).bind fun b => do
    let dev := b.development
    let k := ["Offset", "atIndex"]
    let some (ns, _) := dev.familySpec k | return false
    let path := fun x => (⟨⟨default, "Copy"⟩, [⟨default, x⟩]⟩ : Surface.Path)
    let vec := Numeric.Vector.vec (.bool : Core.Ty 0) 2
    let flags ← dev.exported (path "flags") vec
    let lookup := fun widths args => b.specialize (path "get") widths args (.arr .nat (.arr vec .bool))
    let read := fun widths => do
      let f ← lookup widths [.bool, .nat]
      letI := dev.world.types
      return (show Bool from f.term.value dev.world.runtime Fin.elim0 (42 : Nat)
        (flags.term.value dev.world.runtime Fin.elim0))
    let l ← read [0, 2]
    let r ← read [1, 1]
    return l && !r && (dev.world.lookup k).isNone && (dev.world.familyAt k).isSome &&
      (ns.typeAt ["slot"]).isNone && (ns.typeBindingAt ["slot"]).isSome &&
      ns.typeBindingAt ["slot"] == ns.typeBindingAt ["A", "slot"] &&
      ns.typeBindingAt ["slot"] != ns.typeBindingAt ["B", "slot"] &&
      !(lookup [2, 0] [.bool, .nat]).isOk && !(lookup [2] [.bool, .nat]).isOk &&
      !(lookup [1, 1] [.nat, .bool]).isOk

#guard [Surface.Target.hol, .isabelle].all fun t => (readFrozen t).toOption == some true

-- Calls through a re-export use the final class inventory. Both
-- dictionaries have the same type, so their order is observable.
private def selectors : Sources := [("selectors.lem", "
  class (P 'a) val keep : 'a -> bool end
  class (Q 'a) val drop : 'a -> bool end
  instance (P bool) let keep b = b end
  instance (Q bool) let drop b = false end
  val front [`select`] : forall 'a ''n. Q 'a, P 'a; ''n >= 1 => vector 'a ''n -> bool
  let front xs = if drop xs.[0] then false else keep xs.[0]
  val phantom [`hidden`] : forall 'a ''w. P 'a; ''w >= 2 => 'a -> bool
  let phantom x = keep x")]

private def selection : Sources := [("read.lem", "
  include import Selectors
  assert yes : select [|true; false|]
  assert no : front [|false|]")]

private def qualified (t : Surface.Target) : Bool :=
  match (linkSources t selectors).bind fun d => linkAfter d selection with
  | .error _ => false
  | .ok d =>
    let path : Surface.Path := ⟨⟨default, "Read"⟩, [⟨default, "hidden"⟩]⟩
    let w := d.development.world
    let ty := Core.Ty.arr (n := 0) .bool .bool
    let value := fun (k : Nat) =>
      (d.specializeQualified path [k] [.bool] ty).toOption.map fun b =>
        (show Bool → Bool from @Core.Term.value 0 w.types w.frag ty w.runtime b.term Fin.elim0) true
    d.development.claims.map Claim.run == [true, false] && value 2 == some true && (value 1).isNone &&
      !(d.specialize path [2] [.bool] (.arr (.prod ty .bool) ty)).isOk

#guard [Surface.Target.hol, .isabelle].all fun t =>
  qualified t && (run t (selection ++ selectors)).toOption == some [true, false] &&
  !(run t (selection ++ selectors.map fun (k, src) =>
    (k, src.replace "instance (Q bool) let drop b = false end" ""))).isOk &&
  !(run t (selectors ++ [("bad.lem", "open import Selectors
    assert bad : select ([||] : vector bool 0)")])).isOk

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

-- A generated option uses the same constructors as a source match.
private def maybe : Sources := [("maybe.lem", "type maybe 'a = Nothing | Just of 'a
  declare hol target_rep type maybe 'a = `option` 'a
  declare isabelle target_rep type maybe 'a = `option` 'a
  declare hol target_rep function Nothing = `NONE`
  declare isabelle target_rep function Just = `Some`")]

private def mode : Sources := [("mode.lem", "open import Maybe Relations
  let hit (x : bool) = match first x with Nothing -> false | Just y -> y end
  assert yes : hit true
  assert no : hit false")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (linkSources t (mode ++ maybe ++ relations)).toOption.any fun d =>
    d.development.claims.map Claim.run == [true, false] && d.foreignSites.length == 2

#guard !(run .hol (relations ++ [("maybe.lem", "type maybe 'a = Just of 'a | Nothing")])).isOk

private def nums := num.map fun (path, text) => (path, text ++ "
    type integer type rational
    val integerFromNat : nat -> integer
    val rationalFromInteger : integer -> rational
    val rationalDiv : rational -> rational -> rational
    val rationalLess : rational -> rational -> bool")

private def machine (w : String) : Sources := [
  ("machine_word.lem", "open import Num
    type mword 'a
    type ty" ++ w ++ "
    val proverWordFromInteger : forall 'a. integer -> mword 'a
    val word_extract : forall 'a 'b. nat -> nat -> mword 'a -> mword 'b
    declare hol target_rep function word_extract lo hi v = `words$word_extract` hi lo v
    declare isabelle target_rep function word_extract lo hi v = `Word.slice` lo v
    val getBit : forall 'a. mword 'a -> nat -> bool"),
  ("use.lem", "open import Machine_word Num
    type word = mword ty" ++ w ++ "
    let full : word = proverWordFromInteger (integerFromNat 255)
    let s : word = word_extract 1 2 full
    let one = rationalFromInteger (integerFromNat 1)
    let three = rationalFromInteger (integerFromNat 3)
    assert fraction : rationalLess (rationalDiv one three) one
    assert bitset : getBit s 3")]

-- HOL masks the extracted field. Isabelle ignores its high endpoint.
#guard (run .hol (machine "8" ++ nums)).toOption == some [true, false]
#guard (run .isabelle (machine "8" ++ nums)).toOption == some [true, true]
#guard (run .isabelle (machine "3" ++ nums)).toOption == some [true, false]
#guard rejects "machine_word" "type mword 'a" "width"
#guard !(run .hol [("machine_word.lem", "type ty8 type ty16")]).isOk
#guard !(run .hol [("machine_word.lem", "type ty8 type ty16 = bool")]).isOk

-- The inline size wins over the instance payload, but the dictionary
-- must still be present at the concrete call site.
private def sizedWord := "open import Num
  type ty8 type mword 'a
  class (Size 'a) val size : nat end
  val native_size : forall 'a. nat
  let inline {hol;isabelle} size = native_size
  instance (Size ty8) let size = 1 end
  val width : forall 'a. Size 'a => mword 'a -> nat
  let width _ = size
  val wordFromBitlist : forall 'a. Size 'a => list bool -> mword 'a
  val lsb : forall 'a. mword 'a -> bool"

private def sized (t : Surface.Target) (src : String) := run t (num ++ [
  ("machine_word.lem", src), ("use.lem", "open import Num Machine_word
    let bits : mword ty8 = wordFromBitlist [false; true]
    assert low : lsb bits
    assert large : natLess 7 (width bits)")])

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (sized t sizedWord).toOption == some [true, true] &&
  (sized t (sizedWord.replace "let inline {hol;isabelle} size = native_size" "")).toOption ==
    some [true, false] &&
  !(sized t (sizedWord.replace "Size 'a => list" "list")).isOk &&
  !(sized t (sizedWord.replace "instance (Size ty8) let size = 1 end" "")).isOk

-- The same HOL token is a checked Boolean equation or an integer
-- printer obligation, according to the canonical subject and scheme.
private def signedPrinter := "type int val intNegate : int -> int
  declare hol target_rep function intNegate x = `~` x"

#guard (linkSources .hol [("bool.lem", neg "x = `~` x"), ("num.lem", signedPrinter)]).toOption.any
  fun d => d.foreignSites.length == 1

#guard !(run .hol [("num.lem", signedPrinter.replace "`~`" "`notANegation`")]).isOk
#guard rejects "num" (signedPrinter ++ "
  declare ascii_rep function intNegate = `neg`
  declare hol target_rep function neg x = x") "duplicate"

private def unmapped : Sources := [
  ("num.lem", "type natural"),
  ("num_extra.lem", "open import Num val naturalOfString : string -> natural")]

#guard (linkSources .isabelle unmapped).toOption.any fun d =>
  (d.development.world.lookup ["Num_extra", "naturalOfString"]).isNone
#guard !(run .isabelle (unmapped ++ [("use.lem", "open import Num_extra let f = naturalOfString")])).isOk

private def sets : Sources := [
  ("basic_classes.lem", "type ordering = LT | EQ | GT
    class (SetType 'a) val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering end
    instance (SetType bool) let setElemCompare x y = EQ end"),
  ("set.lem", "open import Basic_classes
    val empty : forall 'a. SetType 'a => set 'a
    val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool
    declare hol target_rep function member = infix `IN`
    declare isabelle target_rep function member = infix `\\<in>`"),
  ("set_extra.lem", "open import Basic_classes Set
    val universal : forall 'a. SetType 'a => set 'a")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t (sets ++ [("client.lem", "open import Basic_classes Set Set_extra
     assert yes : member true universal
     assert no : Set.member false Set.empty")])).toOption == some [true, false]

#guard !(run .hol (sets.map fun (k, s) => (k, s.replace "[`member`]" "[`other`]"))).isOk
#guard rejects "set_helpers" "val fold : forall 'a 'b. ('a -> 'b -> 'b) -> set 'a -> 'b -> 'b"
  "missing collection interpretation"

-- The map printer uses the protected carrier. Lookup returns the
-- imported source constructor even though the two backend templates differ.
private def maps : Sources := [
  ("map.lem", "open import Basic_classes Set Maybe
    type map 'k 'v
    declare hol target_rep type map = `fmap`
    declare isabelle target_rep type map = `Map.map`
    class (MapKeyType 'a) val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering end
    default_instance forall 'a. SetType 'a => (MapKeyType 'a)
      let mapKeyCompare = setElemCompare
    end
    val empty : forall 'k 'v. MapKeyType 'k => map 'k 'v
    val lookup : forall 'k 'v. MapKeyType 'k => 'k -> map 'k 'v -> maybe 'v
    declare hol target_rep function lookup k m = `FLOOKUP` m k
    declare isabelle target_rep function lookup k m = ``m k"),
  ("use.lem", "open import Basic_classes Maybe Map
    assert absent : match lookup true (Map.empty : map bool bool) with
      Nothing -> true | Just x -> false end")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (linkSources t (maps ++ maybe ++ sets)).toOption.any fun d =>
    d.development.claims.map Claim.run == [true] && d.foreignSites.length == 5

private def badPrinter (t : Surface.Target) (old new : String) : Bool :=
  !(run t ((maps ++ maybe ++ sets).map fun (k, s) => (k, s.replace old new))).isOk

#guard badPrinter .hol "`fmap`" "`Map.map`"
#guard badPrinter .isabelle "`Map.map`" "`fmap`"
#guard badPrinter .hol "`FLOOKUP` m k" "`FLOOKUP` k m"
#guard badPrinter .isabelle "``m k" "``k m"
#guard badPrinter .hol "infix `IN`" "infix `UNION`"
#guard badPrinter .isabelle "infix `\\<in>`" "infix `\\<union>`"

-- The selected empty representation may be typechecked in an inactive
-- method. It must never become an ordinary value, even through an alias.
private def defaults : Sources := [
  ("basic_classes.lem", "type ordering = LT | EQ | GT
    val defaultCompare [`cmp`] : forall 'a. 'a -> 'a -> ordering
    declare hol target_rep function defaultCompare =
    declare isabelle target_rep function defaultCompare =
    class (SetType 'a) val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering end
    default_instance forall 'a. (SetType 'a) let setElemCompare = cmp end"),
  ("set.lem", "include import Basic_classes
    val emptyBy : forall 'a. ('a -> 'a -> ordering) -> set 'a
    val empty : forall 'a. SetType 'a => set 'a
    val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool
    assert present : member true empty")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (linkSources t defaults).toOption.any fun d =>
    d.development.claims.map Claim.run == [false] && d.foreignSites.isEmpty &&
    d.development.world.vacant ["Basic_classes", "defaultCompare"] &&
    d.development.world.vacant ["Set", "emptyBy"] &&
    ["Set.cmp", "Set.emptyBy"].all fun x =>
      !(linkAfter d [("use.lem", "import Set let escape = " ++ x)]).isOk

#guard !(run .hol (defaults.map fun (k, s) => (k, s.replace "{ocaml;coq}" ""))).isOk
#guard !(run .isabelle (defaults.map fun (k, s) => (k, s.replace "ordering) -> set" "bool) -> set"))).isOk
#guard !(run .hol [("bad.lem", "let f = true declare hol target_rep function f =")]).isOk
#guard !(run .hol [("bad.lem", "val f : bool declare hol target_rep function f = let f = true")]).isOk

#guard rejects "basic_classes" "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool"
  "full predicate interpretation"

-- An empty representation does not relax an interpreted key's signature.
#guard !(run .hol [("basic_classes.lem", "val unsafe_structural_equality : bool
  declare hol target_rep function unsafe_structural_equality =")]).isOk
#guard !(run .hol [("num.lem", "val natLess : bool declare hol target_rep function natLess =")]).isOk

-- Link under an arbitrary certified interpretation. The source uses both
-- unbounded quantification and Leibniz equality after re-export.
namespace Logical
open scoped Shallow

example (D T : Core.TypeModel) (s : Core.Scheme)
    (c : (predicateBasis (D := D) none T).frag.Const s) : False := by
  cases c.val.property

example (D : Core.TypeModel) (q : Predicates D) :
    let b := predicateBasis (some q) D
    let c : b.frag.Const ⟨1, .arr (.arr (.param 0) .bool) .bool⟩ := ⟨⟨.all, rfl⟩, rfl⟩
    (b.symbolEq _ c c).isSome = true := by lem_rfl

private def fs := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
    declare hol target_rep function unsafe_structural_equality = infix `=`
    declare isabelle target_rep function unsafe_structural_equality = infix `=`",
  "check.lem" => "include import Basic_classes
    assert same : forall f. unsafe_structural_equality (f : bool -> bool) f"]

example (q : (D : Core.TypeModel) → Predicates D) :
    (linkFiles .hol fs.val (some q)).isOk = true := by lem_rfl
example (q : (D : Core.TypeModel) → Predicates D) :
    (linkFiles .isabelle fs.val (some q)).isOk = true := by lem_rfl

private noncomputable def batch :=
  Shallow.success (linkFiles .hol fs.val (some fullPredicates)) (by decide +kernel)

private noncomputable def d := Linked.mk batch.val.1 ⟨fs.val, fs.property, batch.val.2⟩

example : linkSources .hol _ (some fullPredicates) = .ok d :=
  linkSources_of_files fs.property batch.property

private noncomputable def ref :=
  lem_export% d.development ["Check", "unsafe_structural_equality"] Library.Basic.Op.structural.scheme

example (f g : Nat → Bool) :
    ref.apply (fun _ => ⟨Nat → Bool, fun _ => false⟩) f g = true ↔ f = g :=
  ((ToIsabelle.Basic.structural? d ["Check", "unsafe_structural_equality"]).get (by lem_rfl)).property.1.shallow
    ref (by lem_rfl) (fun _ => ⟨Nat → Bool, fun _ => false⟩) f g

end Logical

namespace Profiles
open scoped Shallow
open Library
open Elaboration (Job)

private def base := lem_files% [
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "function_extra.lem" => "open import Maybe
    val THE : forall 'a. ('a -> bool) -> maybe 'a
    declare hol target_rep function THE = `$THE`
    declare isabelle target_rep function THE = `The_opt`",
  "basic_classes.lem" => "type ordering = LT | EQ | GT",
  "map.lem" => "open import Basic_classes
    type map 'k 'v
    class (MapKeyType 'k) val {ocaml;coq} mapKeyCompare : 'k -> 'k -> ordering end"]

private def more := lem_files% [
  "map_extra.lem" => "open import Map
    val toList : forall 'k 'v. MapKeyType 'k => map 'k 'v -> list ('k * 'v)"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

example (p : Prepared t) : p.collections .lookup = p.results?.map p.carriers.lookup := rfl
example (p : Prepared t) : p.collections .mapUnion = some (p.carriers.mapUnion t) := rfl

private def wrong := lem_files% ["maybe.lem" => "type maybe 'a = Just of 'a | Nothing",
  "function_extra.lem" => "open import Maybe val THE : forall 'a. ('a -> bool) -> maybe 'a"]
private def invalid := lem_files% ["function_extra.lem" => "val THE : bool let THE = true"]

example (ok : t = .hol ∨ t = .isabelle) :
    (linkFiles t wrong.val (profile := mathematical t)).isOk = false := by
  rcases ok with rfl | rfl <;> lem_rfl

example (ok : t = .hol ∨ t = .isabelle) :
    (linkFiles t invalid.val (profile := mathematical t)).isOk = false := by
  rcases ok with rfl | rfl <;> lem_rfl

example (ok : t = .hol ∨ t = .isabelle) : (linkFiles t base.val).isOk = false := by
  rcases ok with rfl | rfl <;> lem_rfl

example (op : Structural.Description.Operator) (ok : t = .hol ∨ t = .isabelle) :
    (linkFiles t base.val (profile := { description? := some op })).isOk := by
  rcases ok with rfl | rfl <;> lem_rfl

private noncomputable def batch :=
  Shallow.success (linkFiles t base.val (profile := mathematical t)) (by rcases on with rfl | rfl <;> lem_rfl)

private noncomputable def start := Linked.mk (batch t on).val.1 ⟨base.val, base.property, (batch t on).val.2⟩

example : linkSources t _ (profile := mathematical t) = .ok (start t on) :=
  linkSources_of_files base.property (batch t on).property

private noncomputable def linked :=
  more.resume (start t on) (by rcases on with rfl | rfl <;> lem_rfl)

private def theJob : Job → Bool
  | .install s ⟨_, .spec _ none _⟩ p =>
    decide (s.path = ["Function_extra"] ∧ p = Structural.Description.publication)
  | _ => false

private theorem exportKey :
    (Shallow.value? (linked t on).development Structural.Description.key Structural.descriptionScheme).map (·.key) =
      some Structural.Description.key := by
  rw [← Structural.Description.sourceScheme_eq]
  rcases on with rfl | rfl <;> lem_rfl

private noncomputable def exported :=
  (Shallow.value? (linked t on).development Structural.Description.key Structural.descriptionScheme).get
    (by simpa using congrArg Option.isSome (exportKey t on))

example : ∃ (old : List Core.TypeCtor) (h : (Structural.Maybe.group old).Realizes (linked t on).prepared.types),
    DescriptionEquation h (exported t on) := by
  have hit : (linked t on).development.files.jobs.any theJob := by rcases on with rfl | rfl <;> lem_rfl
  obtain ⟨j, mem, h⟩ := List.any_eq_true.mp hit
  unfold theJob at h
  split at h <;> simp at h
  obtain ⟨path, rfl⟩ := h
  have key := exportKey t on
  rw [show Shallow.value? _ _ _ = some (exported t on) from (Option.some_get _).symm] at key
  exact (linked t on).description_value mem path (exported t on) (Option.some.inj key)

private def entriesJob : Job → Bool
  | .install s ⟨_, .spec x ..⟩ p =>
    decide (s.key x.val = Collections.Op.entries.slot.key ∧ p = Collections.Op.entries.publication)
  | _ => false

example : Collections.Realized .entries
    ((linked t on).prepared.carriers.entries (fun _ _ => [])) (linked t on).development.world.frame := by
  let d := linked t on
  have hit : d.development.files.jobs.any entriesJob := by rcases on with rfl | rfl <;> lem_rfl
  have lib : d.prepared.collections? = some (fullCollections t) :=
    (prepare_profile (linkFiles_prepared (batch t on).property)).1
  obtain ⟨j, mem, h⟩ := List.any_eq_true.mp hit
  unfold entriesJob at h
  split at h <;> simp at h
  obtain ⟨path, rfl⟩ := h
  obtain ⟨_, _, _, eq, law⟩ := d.collection (o := .entries) mem path
  rw [d.prepared.collections_eq lib] at eq
  cases Option.some.inj eq
  exact law
end Profiles

namespace Verifiers
open scoped Shallow

private def eqSpec := lem_files% ["basic_classes.lem" => "
  class (Eq 'a)
    val (=) [`isEqual`] : 'a -> 'a -> bool
    val (<>) [`isInequal`] : 'a -> 'a -> bool
  end
  val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
  default_instance forall 'a. (Eq 'a)
    let (=) = unsafe_structural_equality
    let (<>) x y = false
  end"]

private def list := lem_files% ["list.lem" => "
  open import Basic_classes
  val null : forall 'a. list 'a -> bool
  let null xs = match xs with [] -> true | _ -> false end
  let inline {isabelle} null xs = (xs = [])"]

private def wrongMethod := lem_files% ["list.lem" => "
  open import Basic_classes
  val null : forall 'a. list 'a -> bool
  let null xs = match xs with [] -> true | _ -> false end
  let inline {isabelle} null xs = (xs <> [])"]

private def replaced (files : List Surface.File) (q : (D : Core.TypeModel) → Predicates D) : Check Bool :=
  (linkFiles .isabelle (eqSpec.val ++ files) (some q)).map fun b =>
    b.2.files.extension.replaced.contains ["List", "null"]

example (q) : replaced list.val q = .ok true := by lem_rfl
example (q) : (replaced wrongMethod.val q).isOk = false := by lem_rfl

private def usesMaybe (body : String) : Sources := [
  ("maybe.lem", "open import Function
    type maybe 'a = Nothing | Just of 'a
    val maybe : forall 'a 'b. 'b -> ('a -> 'b) -> maybe 'a -> 'b
    let maybe d f x = match x with Just a -> " ++ body ++ " | Nothing -> d end
    val fromMaybe : forall 'a. 'a -> maybe 'a -> 'a
    let fromMaybe d x = match x with Just v -> v | Nothing -> d end
    let inline {isabelle;hol} fromMaybe d = maybe d id"),
  ("function.lem", "let id x = x")]

private def resumeMaybe (t : Surface.Target) (body : String) : Check (List Bool) :=
  (linkSources t (usesMaybe body)).bind fun d =>
    (linkAfter d [("observe.lem", "import Maybe
      assert present : Maybe.fromMaybe false (Maybe.Just true)
      assert absent : Maybe.fromMaybe false Maybe.Nothing")]).map fun v =>
      v.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (resumeMaybe t "f a").toOption == some [true, false] &&
    match resumeMaybe t "d" with
    | .error e => e.message == "no checked equation for target representation"
    | .ok _ => false

open Elaboration Directives.Linker

private noncomputable def basic :=
  Shallow.success (Standard.linkFiles .isabelle eqSpec.val (some fullPredicates)) (by decide +kernel)

private noncomputable def eqWorld := Linked.mk basic.val.1 ⟨eqSpec.val, eqSpec.property, basic.val.2⟩
private noncomputable def linked := lem_resume% eqWorld list

private def nullJob : Job → Bool
  | .install s ⟨_, .value (.inline (.only ts) b)⟩ p =>
    decide (s.path = ["List"] ∧ p = annotateKey ["List", "null"]) &&
      (Classes.Adapter.replacement s (.value (.inline (.only ts) b))).isNone
  | _ => false

-- The continued link gives a lowering and agreement at every assignment,
-- even though the structural equality primitive is noncomputable.
example : ∃ s l ts b,
    Job.install s ⟨l, .value (.inline (.only ts) b)⟩ (annotateKey ["List", "null"]) ∈ linked.development.files.jobs ∧
    Realized .isabelle s (.value (.inline (.only ts) b)) (annotateKey ["List", "null"]) linked.development.world := by
  have hit : linked.development.files.jobs.any nullJob := by lem_rfl
  obtain ⟨j, mem, h⟩ := List.any_eq_true.mp hit
  unfold nullJob at h
  split at h <;> simp at h
  obtain ⟨⟨path, rfl⟩, plain⟩ := h
  exact ⟨_, _, _, _, mem, linked.inlineBinding mem ⟨by simp [path], rfl, plain⟩ rfl⟩

end Verifiers

namespace Overrides
open scoped Shallow

private def dep := lem_files% ["fallback.lem" =>
  "val missing : forall 'a. 'a -> 'a -> 'a
   declare ascii_rep function missing = `defaultValue`
   declare hol target_rep function missing =
   declare isabelle target_rep function defaultValue ="]
private def more := lem_files% [
  "client.lem" => "import Pick
    assert head : Pick.N.choose true false
    assert tail : Pick.N.choose false true",
  "pick.lem" => "import Fallback
    module N = struct
      val choose : forall 'b. 'b -> 'b -> 'b
      let inline choose = Fallback.defaultValue
      let inline {hol;isabelle} choose x y = x
    end"]

private def h := lem_resume% (lem_standard% dep .hol) more
private def i := lem_resume% (lem_standard% dep .isabelle) more
private def scheme : Core.Scheme := ⟨1, .arr (.param 0) (.arr (.param 0) (.param 0))⟩
private def hol := lem_export% h.development ["Pick", "N", "choose"] scheme
private def isa := lem_export% i.development ["Pick", "N", "choose"] scheme

example (A : HOL.Pointed) (x y : A.carrier) : (lem_at% hol [A]) x y = x := by lem_rfl
example (A : HOL.Pointed) (x y : A.carrier) : (lem_at% isa [A]) x y = x := by lem_rfl
example : h.development.claims.map Claim.run = [true, false] := by lem_rfl
example : i.development.claims.map Claim.run = [true, false] := by lem_rfl
example : h.development.world.vacant ["Fallback", "missing"] = true := by lem_rfl

-- The prepass sees a valid pair. It cannot authorize a default at the
-- same span when the actual input lacks the selected adjacent sibling.
private def stale (t : Surface.Target) (override : String) : Check Bool := do
  let src := "val x : bool val y : bool
    declare hol target_rep function x =
    declare isabelle target_rep function x = ;;
    let inline y = x\n"
  let file := fun suffix => [("a.lem", src ++ suffix)]
  let fs ← Elaboration.parseSources (file "let inline {hol;isabelle} y = true")
  (prepare t fs).map fun p => (p.start (file "let inline {hol;isabelle} y = true")).isOk &&
    !(p.start (file override)).isOk

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ["", "let intermediate = true let inline {hol;isabelle} y = true",
    "let inline {hol;isabelle} y = [true]", "let inline {hol;isabelle} y = x"].all fun text =>
    (stale t text).toOption == some true

#guard !(run .hol [("a.lem", "val x : bool declare hol target_rep function x =
  val y : list bool let inline y = x let inline {hol} y = [true]")]).isOk
#guard !(run .isabelle [("a.lem", "let x = false val y : bool
  let inline y = x let inline {isabelle} y = true")]).isOk

end Overrides

namespace Nested
open scoped Shallow

-- The outer x ranges over the parameter, while the inner x is Boolean.
private noncomputable def domains {ss} (fs : Shallow.Parsed ss) : Option (List Nat) :=
  (linkFiles .hol fs.val (some fullPredicates)).toOption.map
    fun d => d.2.obligations.map (·.body.params.length)

example : domains (lem_files% ["scope.lem" => "val both : bool -> bool -> bool let both a b = if a then b else false
    lemma nested : (forall p x. both (p x) (forall x. both x true))"]) = some [1] := by lem_rfl

example : domains (lem_files% ["scope.lem" => "val both : bool -> bool -> bool let both a b = if a then b else false
    lemma nested : (forall p x. both (p x) (exists y. p y))"]) = some [1] := by lem_rfl

example : domains (lem_files% ["scope.lem" => "val both : bool -> bool -> bool let both a b = if a then b else false
    lemma nested : (forall p x. both (p x) (forall y. both (p y) missing))"]) = none := by lem_rfl

example : domains (lem_files% ["scope.lem" => "val both : bool -> bool -> bool let both a b = if a then b else false
    lemma nested : (forall p x. both (p x) (forall y. p))"]) = none := by lem_rfl

end Nested

namespace Mathematical
open scoped Shallow
open Library.Numbers

private def fs := lem_files% [
  "use.lem" => "include import Num let lower x = realFloor (realSqrt x)",
  "num.lem" => "type real
    type integer
    val realSqrt : real -> real
    declare hol target_rep function realSqrt = `sqrt`
    declare isabelle target_rep function realSqrt = `sqrt`
    val realFloor : real -> integer
    declare hol target_rep function realFloor = `flr`
    declare isabelle target_rep function realFloor = `floor`"]

#guard !(linkFiles .hol fs.val).isOk

#guard !(linkSources .hol [("num.lem", "val realFloor : bool declare hol target_rep function realFloor =")]).isOk
#guard !(linkSources .hol [("num.lem", "type real = bool")]).isOk
#guard !(linkSources .isabelle [("num.lem", "type float64 declare isabelle target_rep type float64 = `int`")]).isOk

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (linkSources t [("num.lem", "type float32
    declare hol target_rep type float32 = `XXX`
    declare isabelle target_rep type float32 = `???`")]).toOption.any fun d =>
    d.foreignSites.length == 1

private noncomputable def client (t : Surface.Target) (on : t = .hol ∨ t = .isabelle) :=
  Shallow.success (linkFiles t fs.val none (some (fullReals t))) (by rcases on with rfl | rfl <;> lem_rfl)

private abbrev scheme : Core.Scheme := ⟨0, .arr Fields.ty Library.Scalar.integer⟩
private noncomputable def lower (t : Surface.Target) (on : t = .hol ∨ t = .isabelle) : ℝ → Int :=
  let batch := (client t on).val
  let x := (Shallow.value? batch.2 ["Use", "lower"] scheme).get (by rcases on with rfl | rfl <;> lem_rfl)
  let lift := fun D => @Core.Val 0 D Fin.elim0 scheme.body
  cast (congrArg lift batch.1.realTypes.symm) (x.apply Fin.elim0)

example (x : ℝ) : lower .hol (.inl rfl) x = ⌊Fields.sqrt holNumbers (0 : ℝ) x⌋ := by lem_rfl
example (x : ℝ) : lower .isabelle (.inr rfl) x = ⌊Fields.sqrt .isabelle () x⌋ := by lem_rfl

end Mathematical
end Silmaril.Logic.Lem.Standard.Tests
