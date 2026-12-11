module

public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Directives.Linker.Combinators
public import Silmaril.Logic.Lem.Directives.Linker.BooleanTokens.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Directives.Linker.Hooks
meta import Silmaril.Logic.Lem.Directives.Linker.Combinators
meta import Silmaril.Logic.Lem.Directives.Linker.BooleanTokens.Defs
import Silmaril.Logic.Lem.ToHOL.Defs
meta import Silmaril.Logic.Lem.ToHOL.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Directives through the common parser, scheduler, checker and runtime -/

namespace Silmaril.Logic.Lem.Directives.Linker.Tests
open Core Elaboration

private def link (ss : Sources) (t : Surface.Target := .hol) :=
  linkSourcesWith (rules t) TypeModel.unit (adapter t TypeModel.unit).hooks ss

private def results (text : String) (t : Surface.Target := .hol) : Option (List Bool) :=
  (link [("test.lem", text)] t).toOption.map fun b => b.development.claims.map (·.run)

private def fails (text why : String) : Bool :=
  match link [("test.lem", text)] with
  | .ok _ => false
  | .error e => e.message.contains why

-- The primary and its pending aliases carry the same written grouping.
private def grouped (defn value : String) :=
  "val f [`foo`] : bool * bool * bool " ++ defn ++ " = " ++ value

#guard ["let f", "let foo", "let inline f", "let inline foo"].all fun defn =>
  results (grouped defn "(true, false, true)") == some [] &&
    fails (grouped defn "(true, (false, true))") "tuple grouping"

private def groupedUse (arg : String) := link [
  ("base.lem", "val f [`foo`] : bool * (bool * bool) -> bool
    declare ascii_rep function foo = `keep`
    let inline keep x = true"),
  ("use.lem", "import Base assert call : Base.foo " ++ arg)]

#guard ((groupedUse "(true, (true, false))").toOption.map fun b => b.development.claims.map (·.run)) == some [true]
#guard !(groupedUse "(true, true, false)").isOk

#guard fails "val f [`foo`] : bool * bool * bool let foo = (true, true, false)
  declare hol target_rep function foo = (true, (true, false))" "tuple grouping"

private def base := ("base.lem", "declare rename module = renamed
  module N = struct
    val const : forall 'a 'b. 'a -> 'b -> 'a
    let inline const x y = x
    declare ascii_rep function const = `keep`
    declare {hol} ascii_rep function const = `printer`
    declare {hol} rename function const = named
    declare compile_message const = \"earlier\"
    declare compile_message const = \"latest\"
    declare non_exec termination_argument const = manual
    declare set_flag flag = ignored
  end")

private def client := ("client.lem", "import Base module Q = Base.N
  declare ascii_rep function Q.keep = `localKeep`
  val partial : bool -> bool -> bool
  let partial x = Q.keep x
  assert captured : partial true false
  assert direct : localKeep false true
  assert shadow : let localKeep = true in localKeep
  assert over : Q.const (fun x -> x) false true")

private def inspect {inputs} (b : DevelopmentWith (rules .hol) TypeModel.unit inputs) : Bool := Id.run do
  let names := publicNames b.exports
  let some n := names.moduleAt ["Base", "N"] | return false
  let some m := names.moduleAt ["Base"] | return false
  let key := ["Base", "N", "const"]
  let pres := presentation n.val .hol ⟨.function, key⟩
  let modPres := presentation m.val .hol ⟨.mod, ["Base"]⟩
  let some c := b.claim? ["Client", "direct"] | return false
  let .bool false := c.term.erase | return false
  return b.claims.map (·.run) == [true, false, true, true] &&
    modPres.renamed == some "Renamed" && pres.ascii == some "printer" &&
    pres.renamed == some "named" && pres.message == some "latest" && pres.automatic == some false &&
    n.val.values.lookup "keep" == some key && (n.val.values.lookup "printer").isNone &&
    (n.val.values.lookup "named").isNone && (b.world.lookup ["Client", "localKeep"]).isNone

#guard ((link [client, base]).toOption.map fun b => inspect b.development) == some true

private def continuation : Bool := Id.run do
  let .ok seed := link [base] | return false
  let .ok next := parseSources [client] | return false
  let .ok all := linkAfter (adapter .hol TypeModel.unit).hooks seed.development next | return false
  return inspect all

#guard continuation

private def choices := "let inline {hol} select x = x
  let inline {isabelle} select x = false
  assert p : select true"

#guard results "let lem_transform f x = x declare ascii_rep function f = `g`
  declare rename module = trans assert {lem} p : g true" .lem == some [true]
#guard results "val f : bool -> bool declare {hol} ascii_rep function f = `g`
  let inline f x = x assert p : f true" == some [true]
#guard match link [("a.lem", "val f [`name`] : bool let name = true")] with
  | .error _ => false
  | .ok d => (d.development.exports.lookup "A").any fun m =>
    (presentation m.exports .hol ⟨.function, ["A", "f"]⟩).ascii == some "name"
#guard results choices == some [true]
#guard results choices .isabelle == some [false]
#guard results "let lem_transform id x = x let inline wrap x = id x assert one : wrap true" == some [true]
#guard results "let a = true let inline f x = a module M = struct let a = false
  assert frozen : f a end" == some [true]
#guard results "val (++) [`append`] : bool -> bool -> bool let inline append x y = x
  assert alias : true ++ false" == some [true]

-- A separate unrestricted spelling and a second name for that spelling
-- discharge one pending primary. Both names travel through the interface.
private def forward := "val (++) : forall 'a. 'a -> 'a -> 'a
  declare ascii_rep function (++) = `first`
  declare ascii_rep function first = `keep`
  declare {hol} ascii_rep function keep = `displayOnly`
  let inline keep x y = x"

#guard match link [("base.lem", forward),
    ("client.lem", "open import Base assert a : first true false assert b : keep false true")] with
  | .error _ => false
  | .ok d =>
    let b := d.development
    let key := ["Base", "++"]
    b.claims.map (·.run) == [true, false] && (b.exports.lookup "Base").any fun m =>
      m.exports.values.lookup "first" == some key && m.exports.values.lookup "keep" == some key &&
      (m.exports.values.lookup "displayOnly").isNone &&
      (presentation m.exports .hol ⟨.function, key⟩).ascii == some "displayOnly" &&
      (b.world.lookup ["Base", "first"]).isNone && (b.world.lookup ["Base", "keep"]).isNone &&
      (b.world.lookup key).any fun c => c.1.arity == 1

#guard results "val f : bool declare ascii_rep function f = `g`
  let g = true assert p : f" == some [true]
#guard results "val f : bool declare ascii_rep function f = `g`
  let f = false assert p : g" == some [false]
#guard results "val f : bool declare ascii_rep function f = `g`
  let lem_transform g = true assert {lem} p : f" .lem == some [true]
#guard results "module M = struct let f = false end val f : bool
  declare ascii_rep function M.f = `g` let f = true assert p : g" == some [false]
#guard fails "val f : bool declare ascii_rep function f = `f` let f = true" "publication"
#guard fails "val f : bool val g : bool declare ascii_rep function f = `g`" "publication"
#guard fails "val f : bool declare ascii_rep function f = `g`
  declare ascii_rep function f = `g` let f = true" "publication"
#guard (results "val f : bool declare ascii_rep function f = `g`").isNone
#guard (results "val f : bool declare ascii_rep function f = `g` let g = g").isNone
#guard (results "val f : bool declare ascii_rep function f = `g`
  assert early : g let f = true").isNone
#guard (results "val f : forall 'a. 'a -> 'a declare ascii_rep function f = `g`
  let g x = true").isNone
#guard (results "val f : bool declare {hol} ascii_rep function f = `g`
  let f = true assert missing : g").isNone
#guard (results "val f : bool module N = struct declare ascii_rep function f = `g`
  end let f = true").isNone

-- The chosen representation really replaces the body. An unchanged call
-- to f would still contain the conditional and its Data primitive.
private def overrideUsed : Bool := Id.run do
  let text := "val f : bool -> bool let inline f x = if x then true else false
    declare hol target_rep function f a = a assert changed : f false"
  let .ok b := link [("test.lem", text)] | return false
  let some c := b.development.claim? ["Test", "changed"] | return false
  return c.term.erase matches .bool false

#guard overrideUsed
#guard fails "let f = true declare hol target_rep function f = false" "no checked equation"
#guard fails "val f : bool -> bool let f x = x
  declare hol target_rep function f x = true" "no checked equation"
#guard fails "let f x y = x declare hol target_rep function f x y = y" "mismatch"
#guard fails "let f x = x declare hol target_rep function f a b = a" "too many"
#guard fails "let f x = x declare hol target_rep function f a a = a" "distinct"
#guard fails "let inline f x x = x" "distinct"
#guard fails "let lem_transform {hol} f x = x" "target options"
#guard fails "let inline {hol} f x = x let inline f x = x" "duplicate"
#guard fails "let f x = x declare hol target_rep function f x = x
  declare hol target_rep function f y = y" "duplicate"
#guard fails "declare rename module = a declare {hol} rename module = b" "duplicate"
#guard fails "declare compile_message missing = \"warning\"" "unbound"
#guard fails "let f = true declare ascii_rep function f = `bad-name`" "invalid ASCII"
#guard fails "let a = true let f = false declare ascii_rep function f = `a`" "publication"
#guard fails "let f x = x declare hol target_rep function f = `I`" "backend expression"
#guard fails "let f x = x declare hol target_rep function f = infix `+`" "backend expression"
#guard fails "let f x = x declare hol target_rep function f y = infix `+`" "bind arguments"
#guard fails "let f x = x declare hol target_rep function f x = special \"%e%e\" x" "invalid special"
#guard fails "let f x = x declare hol target_rep function f x = special \"%e\" x" "interpretation"
#guard fails "let f = true declare hol target_rep function f =" "undefined"
#guard fails "open import {hol} `BogusTheory`" "unsupported active"
#guard results "declare hol target_rep type list 'a = (list 'a)" == some []
#guard fails "declare hol target_rep type list 'a = list 'b" "unbound type"
#guard fails "declare hol target_rep type bool = nat" "carrier"
#guard fails "declare hol target_rep type bool = `Bool`" "carrier"

private def policy (t : Surface.Target) := (rules t).union (Examples.combinators t) rfl

private def withCombinators (t : Surface.Target) : Hooks (some (policy t)) TypeModel.unit :=
  ((adapter t TypeModel.unit).combine (Examples.quotations t TypeModel.unit) rfl).hooks

-- A recognized token of the right type is still insufficient.
#guard match linkSourcesWith (policy .hol) TypeModel.unit (withCombinators .hol)
    [("test.lem", "val project : forall 'a. 'a -> 'a -> 'a let project x y = y
      declare hol target_rep function project = `K`")] with
  | .ok _ => false
  | .error e => e.message.contains "no checked equation"

private def booleans (t : Surface.Target) : Hooks (some (BooleanTokens.withPatterns t .unit)) .unit :=
  (((adapter t .unit).combine (BooleanTokens.adapter t .unit) rfl).combine
    (Pattern.Linker.adapter t .unit) rfl).hooks

private def booleanError (rep : String) : String :=
  let src := "val f : bool -> bool -> bool let f a b = if a then b else false
    declare hol target_rep function f = infix `" ++ rep ++ "`"
  match linkSourcesWith _ _ (booleans .hol) [("ops.lem", src)] with
  | .ok _ => ""
  | .error e => e.message

-- Disjunction has exactly the same type. A spelling for another target
-- cannot supply even an interpretation of the right connective.
#guard booleanError "/\\" == ""
#guard (booleanError "\\/").contains "no checked equation"
#guard (booleanError "\\<and>").contains "backend expression"

/-- Recheck the entire unmodified Bool.lem, including all original match
expressions and 22 assertions, then use the installed bodies in a client. -/
public def checkBool (t : Surface.Target) (src : String) : Check Bool :=
  let client := "open import Bool assert p : true && (not false) assert q : xor true true"
  (linkSourcesWith _ _ (booleans t) [("use.lem", client), ("bool.lem", src)]).map fun b =>
    let keys := ["not", "&&", "||", "-->", "<->"].map fun x => ["Bool", x]
    b.development.files.extension.replaced == keys &&
      b.development.claims.map (·.run) == List.replicate 23 true ++ [false]

/-- Called on the original Function.lem text by the pinned replay. The input
is the contiguous remainder of the file after the initial source imports. -/
public def checkFunction (t : Surface.Target) (block : String) : Check Bool := do
  let use := ("client.lem", "open import Function
    val captured : bool -> bool -> bool
    let captured x = const x
    assert a : captured true false
    assert b : flip const true false
    assert c : comb id id true
    assert d : apply id false
    assert e : rev_apply true id
    assert f : uncurry const (true, false)
    assert g : curry (uncurry const) false true
    val wrap : forall 'a 'b 'c. (('a * 'b) -> 'c) -> 'a -> 'b -> 'c
    let wrap f a b = curry f a b
    declare hol target_rep function wrap = Function.curry
    declare isabelle target_rep function wrap f = Function.curry f
    assert h : wrap (uncurry const) true false")
  let ss := [use, ("function.lem", block)]
  let withPatterns := ((adapter t .unit).combine (Examples.quotations t .unit) rfl).combine
    (Pattern.Linker.adapter t .unit) rfl
  (linkSourcesWith _ _ withPatterns.hooks ss).map fun d => Id.run do
    let values := d.development.claims.map (·.run)
    let expanded := ((d.development.claims.drop 1).take 4).all fun c => (ToHOL.refs c.term).isEmpty
    let plain := (adapter t .unit).combine (Pattern.Linker.adapter t .unit) rfl
    let .error e := linkSourcesWith _ _ plain.hooks ss | return false
    return values == [true, false, true, false, true, true, false, true] && expanded &&
      d.development.files.extension.replaced.getLast? == some ["Client", "wrap"] &&
      e.message.contains "backend expression"

private def combinatorBlock := "val const : forall 'a 'b. 'a -> 'b -> 'a
  let inline const x y = x
  declare hol target_rep function const = `K`
  let id x = x
  declare hol target_rep function id = `I`
  declare isabelle target_rep function id = `id`
  let comb f g x = f (g x)
  declare hol target_rep function comb = infix `o`
  declare isabelle target_rep function comb = infix `o`
  let flip f x y = f y x
  declare hol target_rep function flip = `combin$C`
  let inline {isabelle} flip f x y = f y x
  val ($) [`apply`] : forall 'a 'b. ('a -> 'b) -> ('a -> 'b)
  let apply f = (fun x -> f x)
  let inline {isabelle;ocaml;hol} apply f x = f x
  let inline rev_apply x f = f x
  val curry : forall 'a 'b 'c. (('a * 'b) -> 'c) -> 'a -> 'b -> 'c
  let curry f = (fun a b -> f (a, b))
  val uncurry : forall 'a 'b 'c. ('a -> 'b -> 'c) -> ('a * 'b) -> 'c
  let uncurry f (a,b) = f a b"

#guard (checkFunction .hol combinatorBlock).toOption == some true
#guard (checkFunction .isabelle combinatorBlock).toOption == some true

-- The declaration and the replacement use different spellings of
-- the same polymorphic source symbol.
private def dependency := ("base.lem", "val first : forall 'a. 'a -> 'a -> 'a
  let first x y = x
  declare ascii_rep function first = `keep`
  val second : forall 'a. 'a -> 'a -> 'a
  let second x y = y")

private def replaceGlobal (ref : String) : Check (List Bool) :=
  let src := "import Base
    val f : forall 'a. 'a -> 'a -> 'a
    let f a b = Base.first a b
    let other = true
    declare hol target_rep function f " ++ ref
  let client := "import Mid
    val call : bool -> bool -> bool
    let call first x = Mid.f x first
    assert one : call false true
    assert two : call true false"
  (link [("client.lem", client), ("mid.lem", src), dependency]).map fun b =>
    if b.development.files.extension.replaced == [["Mid", "f"]] then
      b.development.claims.map (·.run)
    else []

#guard (replaceGlobal "x y = Base.keep x y").toOption == some [true, false]
#guard (replaceGlobal "x = Base.keep x").toOption == some [true, false]
#guard (replaceGlobal "= Base.keep").toOption == some [true, false]
#guard match replaceGlobal "= Base.second" with
  | .error e => e.message.contains "no checked equation"
  | .ok _ => false
#guard match replaceGlobal "x y = Base.keep y x" with
  | .error e => e.message.contains "no checked equation"
  | .ok _ => false

-- The function itself can be bound locally. Introducing the omitted
-- argument must shift the function past the new binder.
#guard results "val f : forall 'a. ('a -> 'a) -> 'a -> 'a
  let f g x = g x
  declare hol target_rep function f h = h
  assert p : f (fun y -> y) true" == some [true]

private abbrev flags : Fragment := ⟨fun _ => Bool⟩
private def tags : SymbolEq ⟨fun _ => Bool⟩ := .ofDecidable (fun _ => inferInstance)

private abbrev flag : Scheme := ⟨1, .bool⟩
private def bit (x : Bool) (a : Ty 1) : Body flags flag :=
  .global ⟨flag, x, fun _ => a⟩

private def mono : Body flags flag := .global ⟨⟨0, .bool⟩, true, Fin.elim0⟩

#guard (compareBodiesWith tags (bit true .bool) (.app (.lam (.var 0)) (bit true .bool))).isSome
#guard (compareBodiesWith tags (bit true .bool) (bit false .bool)).isNone
#guard (compareBodiesWith tags (bit true .bool) (bit true (.param 0))).isNone
#guard (compareBodiesWith tags (bit true .bool) mono).isNone
#guard (compareBodies (bit true .bool) (bit true .bool)).isNone

private abbrev nominal {n} : Ty n := .named ⟨["M"], "t", 0, 0⟩ Fin.elim0 Fin.elim0
private def call (s : Scheme) : Inference.Expr flags 0 := .app (.global (s := s) true) (.bool true)

-- The instantiated result contains substituted empty argument vectors.
-- Looking through a cast of the application to nominal would get stuck.
example : (applicationTypes (n := 0) Fin.elim0 (call ⟨1, .arr (.param 0) nominal⟩)
    (some nominal)).map Prod.fst = some .bool := by decide +kernel

-- The domain and result alone cannot fix the unused type argument.
example : applicationTypes (n := 0) Fin.elim0 (call ⟨1, .arr .bool nominal⟩)
    (some nominal) = none := by decide +kernel

-- The symbol and result type coincide, but the unused parameter can
-- distinguish the instances in a model without parametricity.
local instance : TypeModel := .unit

private noncomputable def sizeFlag : @Model TypeModel.unit flags
  | ⟨1, .bool⟩, _, δ => @decide (Subsingleton (δ 0).carrier) (Classical.propDecidable _)
  | s, _, δ => (@Ty.denote _ .unit δ s.body).point

example : (bit true .bool).value sizeFlag ≠ (bit true (.param 0)).value sizeFlag := by
  classical
  intro h
  have bad : decide (Subsingleton Bool) = decide (Subsingleton Unit) := congrFun h (fun _ => ⟨Unit, ()⟩)
  have := of_decide_eq_true (bad.trans (decide_eq_true inferInstance))
  exact Bool.false_ne_true (Subsingleton.elim false true)

end Silmaril.Logic.Lem.Directives.Linker.Tests
