module

public import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Linking regressions on original source strings -/

namespace Silmaril.Logic.Lem.Elaboration.Tests

local instance : Core.TypeModel := Core.TypeModel.unit

private def one (s : String) : Sources := [("test.lem", s)]

private def values (ss : Sources) (target : Surface.Target := .hol) :
    Check (List (Key × Bool)) :=
  (linkSources target ss).map fun d => d.development.claims.map fun c => (c.key, c.value)

private def fails (ss : Sources) (message : String) : Bool :=
  match linkSources .hol ss with
  | .ok _ => false
  | .error e => e.message.contains message

private def base := ("a.lem", "let x = true module N = struct let y = x end")

private def chain : Sources :=
  [("c.lem", "import B assert alias : B.M.y assert included : B.x assert transitive : A.x"),
   ("b.lem", "import A module M = A.N include A"), base]

-- The kernel compares the whole argument function without cases on a
-- variable index. Repeated occurrences must still agree.
private def identityScheme : Core.Scheme := ⟨1, .arr (.param 0) (.param 0)⟩

example (span : Surface.Span) :
    ((arguments identityScheme (.arr .nat .nat : Core.Ty 0) span).toOption.map Subtype.val)
      = some (fun _ => .nat) := rfl

example (span : Surface.Span) :
    (arguments identityScheme (.arr .nat .bool : Core.Ty 0) span).isOk = false := rfl

example (span : Surface.Span) :
    ((arguments ⟨0, .nat⟩ (.nat : Core.Ty 1) span).toOption.map Subtype.val)
      = some (fun _ => .bool) := rfl

-- A missing argument of a positive-arity scheme still fails recovery.
example (span : Surface.Span) :
    (arguments ⟨1, .nat⟩ (.nat : Core.Ty 1) span).isOk = false := rfl

private def poly := "val id [`same`] : forall 'a. 'a -> 'a
  let id x = x
  val wrap : forall 'b. 'b -> 'b
  let wrap x = (same : 'b -> 'b) x
  assert yes : (wrap : bool -> bool) true"

private def ops := "val (++) : bool -> bool -> bool let (++) x y = if x then false else y
  val (^^) : bool -> bool -> bool let (^^) x y = if x then false else y
  assert l : true ++ true ++ true
  assert r : true ^^ true ^^ true"

private def different := "val x : bool let {hol} x = true let ~{hol} x = false
  theorem proof : x lemma aux : x assert main : x"

private def shadow : Sources := [
  ("b.lem", "open import A let before = x let x = false
    assert old : before assert now : x"), base]

private def inferred : Sources := [
  ("client.lem", "import Mid
    let twice = Mid.F.compose Mid.neg Mid.neg
    assert yes : Mid.F.id (twice true)
    assert local_id : let keep = Mid.F.id in keep true
    assert no : twice false"),
  ("mid.lem", "open import Base module F = Base.Util
    let neg b = if b then false else true"),
  ("base.lem", "module Util = struct
    let id x = x
    let compose f g = fun x -> f (g x)
    end")]

private def inferredOps := "let (++) x y = if x then false else y
  let (^^) x y = if x then false else y
  assert l : true ++ true ++ true
  assert r : true ^^ true ^^ true"

private def annotated : Sources := [
  ("client.lem", "import Base module P = Base.Product
    let choose = false
    let test (x : bool) = x
    assert priority : P.choose test true true false
    assert fresh : P.choose (fun xs -> false) [true] false true
    assert product : P.consume (P.triple true [false] false)
    assert shadow : choose"),
  ("base.lem", "module Product = struct
    let choose (f : 'z -> bool) (x : 'z) (y : 'a) (n : 'a) : 'a =
      let keep (v : 'a) = v in if f x then keep y else n
    val triple : bool -> list bool -> bool -> bool * list bool * bool
    let triple x y z = (x,y,z)
    val consume : bool * list bool * bool -> bool
    let consume xs = true
    end")]

-- Rigid names are local to the definition. Fresh slots are shared
-- across its entire type and instantiated anew at each imported use.
private def mixedFormals : Sources := [
  ("client.lem", "import Base module P = Base.Mixed
    let k = false
    assert lists : P.k true [false]
    assert higher : P.apply P.id true
    assert result : P.constant [true]
    assert grouped : P.take (P.pack true false)
    assert body : P.keep true [false]
    assert shadow : P.k k true"),
  ("base.lem", "module Mixed = struct
    let k (x : 'a) y = x
    let apply f (x : 'a) = f x
    let id x : 'a = x
    let constant x : bool = true
    let pack (x : 'a) y = (x,y,y)
    val take : bool * bool * bool -> bool
    let take p = true
    let keep x y = (x : 'z)
    end")]

#guard [Surface.Target.hol, .isabelle].all fun target =>
  (values mixedFormals target).toOption.map (List.map Prod.snd) == some [true,true,true,true,true,false]

-- Vary each written domain and result independently. The result
-- annotation can determine a hole independently of the named input.
private def innerSources : List String := Id.run do
  let mut sources := []
  for x in ["x", "(x : 'a)"] do
    for y in ["y", "(y : 'b)"] do
      let head := "let f " ++ x ++ " " ++ y
      for t in ["", " : 'a * 'b"] do
        sources := (head ++ t ++ " = (x,(y : 'b))") :: sources
      for t in ["", " : 'a"] do
        sources := (head ++ t ++ " = let z = (x : 'a) in z") :: sources
  for x in ["x", "(x : 'a)"] do
    for t in ["", " : bool"] do
      sources := ("let f (g : 'a -> _) " ++ x ++ t ++ " = g x") :: sources
  return sources

#guard [Surface.Target.hol, .isabelle].all fun t =>
  innerSources.all fun src => (linkSources t (one src)).isOk

private def holes : Sources := [
  ("client.lem", "import Base
    let id x = x
    let wrap x = [x]
    let pick (x : bool) (y : list bool) = x
    assert fresh : Base.both id wrap true pick
    assert signed : Base.forward id true
    assert keep : Base.inner true [false]
    assert negative : Base.inner false true"),
  ("base.lem", "let both (g : 'a -> _) (h : 'a -> _) x k = k (g x) (h x)
    val forward : forall 'b 'a. ('a -> 'b) -> 'a -> 'b
    let forward (g : 'a -> _) x = g x
    let inner x y = let y = (x : 'a) in (y : 'a)")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (values holes t).toOption.map (List.map Prod.snd) == some [true,true,true,false]

-- The same partial type can have distinct instances within one body.
-- Clients supply no type arguments for either imported function.
private def ascriptions : Sources := [
  ("probe.lem", "let f x = ((x,x) : _ * _)
    let apply k x y = let z = (y : _) in k (x : _) z
    let keep x y = let z = ((x,y) : _ * 'b) in (z : 'a * _)
    let empty = ([] : list _)
    let ident = ((fun x -> x) : _ -> _)"),
  ("client.lem", "import Probe
    let pair (p : bool * bool) = true
    let mixed (p : bool * list bool) = true
    let pick (x : bool) (y : list bool) = x
    assert same : pair (Probe.f true)
    assert independent : Probe.apply pick true [false]
    assert named : mixed (Probe.keep true [false])
    assert empty : pick (Probe.ident true) Probe.empty
    assert negative : Probe.apply pick false [true]")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (values ascriptions t).toOption.map (List.map Prod.snd) == some [true,true,true,true,false]

-- The unsigned export now carries the same result key through a module alias.
private def unsigned := annotated.map fun (file, text) => (file, text.replace
  "val triple : bool -> list bool -> bool -> bool * list bool * bool" "")
#guard (values unsigned).toOption.map (List.map Prod.snd) == some [true,true,true,false]
#guard fails (unsigned.map fun (file, text) => (file, text.replace "(x,y,z)" "(x,(y,z))")) "grouping"

private def grouped (client : String) : Sources := [
  ("client.lem", "import Middle module P = Middle.M " ++ client),
  ("middle.lem", "import Base module M = Base.Inner"),
  ("base.lem", "module Inner = struct
    val x [`copy`] : bool * bool * bool let x = (true,false,true)
    val y : bool * (bool * bool) let y = (true,(false,true))
    val use : bool -> bool * bool * bool -> bool let use b p = b
    val take : bool * (bool * bool) -> bool let take p = true
    val give : bool -> bool * (bool * bool) let give b = (b,(b,b))
    end")]

/-- The OCaml replay compares these cases with the pinned compiler.
There is at most one false assertion per case and it comes last. -/
public def accepted : List (Sources × List (Key × Bool)) := [
  (ascriptions, [(["Client","same"], true), (["Client","independent"], true),
    (["Client","named"], true), (["Client","empty"], true), (["Client","negative"], false)]),
  (holes, [(["Client","fresh"], true), (["Client","signed"], true), (["Client","keep"], true),
    (["Client","negative"], false)]),
  (mixedFormals, [(["Client","lists"], true), (["Client","higher"], true), (["Client","result"], true),
    (["Client","grouped"], true), (["Client","body"], true), (["Client","shadow"], false)]),
  (grouped "val keep : bool * bool * bool -> bool * bool * bool
    let keep p = let z = p in if true then z else P.copy
    let id a = a
    val relay : bool * bool * bool -> bool * bool * bool
    let relay = id
    assert given : P.use true (relay P.x)
    assert poly : P.take (id P.y)
    assert forwarded : P.use true (keep P.copy)
    assert shadowed : let copy = P.y in P.use (P.take copy) P.copy",
    [(["Client", "given"], true), (["Client", "poly"], true),
      (["Client", "forwarded"], true), (["Client", "shadowed"], true)]),
  (annotated, [(["Client", "priority"], true), (["Client", "fresh"], true),
    (["Client", "product"], true), (["Client", "shadow"], false)]),
  (inferred, [(["Client", "yes"], true), (["Client", "local_id"], true), (["Client", "no"], false)]),
  ([("c.lem", "import B assert inherited : B.M.N.x assert copied : B.M.x"),
    ("b.lem", "import A module M = struct module N = A import A let x = N.x end"), base],
    [(["C", "inherited"], true), (["C", "copied"], true)]),
  (one "module M = struct let x = true end
    module Before = struct let x = false include M end
    module After = struct include M let x = false end
    assert included : Before.x assert local : After.x", [(["Test", "included"], true), (["Test", "local"], false)]),
  (chain, [(["C", "alias"], true), (["C", "included"], true), (["C", "transitive"], true)]),
  (one poly, [(["Test", "yes"], true)]),
  (one different, [(["Test", "main"], false)]),
  (shadow, [(["B", "old"], true), (["B", "now"], false)]),
  ([("b.lem", "include import A assert direct : N.y"), base], [(["B", "direct"], true)]),
  (one "let outer = false assert inner : let outer = true in outer
      assert outer_value : outer", [(["Test", "inner"], true), (["Test", "outer_value"], false)])]

#guard (values (one inferredOps)).toOption == some [(["Test", "l"], true), (["Test", "r"], false)]
#guard accepted.all fun (ss, expected) => (values ss .ocaml).toOption == some expected

#guard (values (one different)).toOption == some
  [(["Test", "proof"], true), (["Test", "aux"], true), (["Test", "main"], true)]
#guard (values (one "assert non_exec a : true assert {ocaml} b : false") .coq).toOption ==
  some [(["Test", "a"], true)]
#guard (values (one different) .isabelle).toOption ==
  some [(["Test", "proof"], false), (["Test", "aux"], false), (["Test", "main"], false)]
#guard !(linkSources .tex (one "assert x : true")).isOk

-- An inactive inline spelling must preserve the local ASCII alias.
#guard (values (one "val (-->) [`imp`] : bool -> bool -> bool
  let (-->) x y = if x then y else true
  let inline {ocaml;coq} imp x y = false
  assert a : imp false false assert b : true --> false")).toOption ==
    some [(["Test", "a"], true), (["Test", "b"], false)]
#guard fails [base, ("b.lem", "open import A let inline {ocaml} x = false assert p : x")] "no preceding"
#guard fails (one (poly ++ " let {ocaml} same = false")) "ASCII alias"

-- No string flattening. A dot in an escaped identifier is part of one component.
#guard (values (one "module M = struct let x = false end let \\\\M.x = true
  assert a : \\\\M.x
  assert b : M.x")).toOption == some [(["Test", "a"], true), (["Test", "b"], false)]

-- Resolve a group before opening any of its modules. Rightmost opened names win.
#guard (values (one "module M = struct let x = true end
  module N = struct module M = struct let x = false end let x = false end
  open N M assert first : x assert second : M.x")).toOption ==
  some [(["Test", "first"], true), (["Test", "second"], false)]

/-- Distinct types make both the grouped lookup and the shadowed module
observable to the reference typechecker. File markers survive `-ident`. -/
public def moduleOrder : Sources × List String := ([
  ("client.lem", "(* client.lem *) import Z A open A open N M assert p : x assert q : M.x true"),
  ("free.lem", "(* free.lem *) let f = true"),
  ("z.lem", "(* z.lem *) let z = true"),
  ("a.lem", "(* a.lem *) import Dep module M = struct let x = Dep.flag end
    module N = struct module M = struct let x b = b end let x b = b end"),
  ("dep.lem", "(* dep.lem *) let flag = true")],
  ["dep.lem", "a.lem", "z.lem", "client.lem", "free.lem"])

#guard (linkSources .hol moduleOrder.1).toOption.map (fun d => d.development.order.map (·.filename)) ==
  some moduleOrder.2

/-- The missing component has half-open byte range [start, stop). -/
public def moduleErrors : List (String × Nat × Nat) :=
  [("open Missing.", ""), ("module M = struct let x = true end open M M.", ""),
   ("module M = struct let x = true end module M = M.", ""),
   ("module M = struct let x = true end module M = struct open M.", " end")].map fun (pre, post) =>
    (pre ++ "Hidden" ++ post, pre.utf8ByteSize, pre.utf8ByteSize + 6)

#guard moduleErrors.all fun (s, start, stop) =>
  match linkSources .hol (one s) with
  | .ok _ => false
  | .error e => e.message.contains "unknown module" && e.span.start.offset == start && e.span.stop.offset == stop

-- Source tree and local resolution survive inactive backend fixity declarations.
#guard (values (one (ops ++ "
  declare ocaml target_rep function (++) = infix right_assoc 1 `op`
  assert grouped : true ++ true ++ true"))).toOption ==
  some [(["Test", "l"], true), (["Test", "r"], false), (["Test", "grouped"], true)]
#guard (values (one "val (::) : bool -> bool -> bool let (::) x y = y
  assert c : false :: true")).toOption == some [(["Test", "c"], true)]

private def name (x : String) : Surface.Name := ⟨default, x⟩

-- Compute typed Lean functions and data through exported instances.
private def compute : Bool := Id.run do
  let .ok d := linkSources .hol (one (poly ++ "
    val pair : bool * list bool
    let pair = (begin true end, (same : list bool -> list bool) [false; true])
    let f (x : bool) : bool = let g (y : bool) = if x then y else x in g true"))
    | return false
  let b := d.development
  let path := fun x => (⟨name "Test", [name x]⟩ : Surface.Path)
  let .ok pair := b.exported (path "pair") (.prod .bool (.list .bool)) | return false
  let .ok f := b.exported (path "f") (.arr .bool .bool) | return false
  let .ok id := b.exported (path "same") (.arr .nat .nat) | return false
  let a : Bool × List Bool := pair.term.value b.world.model Fin.elim0
  let g : Bool → Bool := f.term.value b.world.model Fin.elim0
  let h : Nat → Nat := id.term.value b.world.model Fin.elim0
  return a == (true, [false, true]) && g true && !(g false) && h 42 == 42 &&
    !(b.exported (path "same") (.arr .bool .nat)).isOk

#guard compute

-- Inspect inferred and checked right spines. Parentheses preserve a
-- grouped inner component. The final component need not be atomic.
private def products : Bool := Id.run do
  let .ok d := linkSources .hol (one "
    let pack (x : 'z) (y : 'a) = (y, (x,false), y)
    let wrap x y = (y, x, x, (y,y))
    val make : forall 'a. 'a -> list 'a * ('a * bool) * ('a -> 'a)
    let make x = ([], (x,false), fun y -> y)") | return false
  let b := d.development
  let path := fun x => (⟨name "Test", [name x]⟩ : Surface.Path)
  let .ok pack := b.exported (path "pack")
    (.arr .nat (.arr .bool (.prod .bool (.prod (.prod .nat .bool) .bool)))) | return false
  let .ok wrap := b.exported (path "wrap")
    (.arr .bool (.arr .nat (.prod .nat (.prod .bool (.prod .bool (.prod .nat .nat)))))) | return false
  let .ok make := b.exported (path "make")
    (.arr .nat (.prod (.list .nat) (.prod (.prod .nat .bool) (.arr .nat .nat)))) | return false
  let p : Nat → Bool → Bool × (Nat × Bool) × Bool := pack.term.value b.world.model Fin.elim0
  let q : Bool → Nat → Nat × Bool × Bool × (Nat × Nat) := wrap.term.value b.world.model Fin.elim0
  let r : Nat → List Nat × (Nat × Bool) × (Nat → Nat) := make.term.value b.world.model Fin.elim0
  let (xs, xy, f) := r 7
  return p 2 true == (true, (2, false), true) && q false 3 == (3, false, false, (3, 3)) &&
    xs.isEmpty && xy == (7, false) && f 8 == 8

#guard products

/-- Rejections shared with the pinned typechecker and dependency resolver. -/
public def rejected : List (Sources × String) := [
  (one "let f x = ((x x : _),x)", "inconsistent type constraints"),
  (one "let f (x : 'a) = ((x,x) : 'b * _)", "partial ascription"),
  (one "let f x = ((x : bool), (x : list _))", "inconsistent type constraints"),
  (one "let ignore x = true let f y = (ignore ([] : list _),y)", "ambiguous hidden"),
  (one "val f : _ -> bool let f x = true", "unsupported type"),
  (one "let bad x y = ((x : 'a), (x : 'b))", "inconsistent type constraints"),
  (one "let bad (x : 'a) y = let x = false in (x : 'a)", "inconsistent type constraints"),
  (one "let bad (g : 'a -> _) (x : bool) = g x", "inconsistent type constraints"),
  (one "let bad (g : 'a -> _) x = (g x) (g x)", "inconsistent type constraints"),
  (one "val bad : forall 'a 'b. ('b -> bool) -> 'a -> bool let bad (g : 'a -> _) x = true", "partial parameter"),
  (one "let ignore x = true let bad (g : 'a -> _) x = ignore []", "ambiguous hidden"),
  (mixedFormals.map fun (file, text) => (file, text.replace "(x,y,y)" "(x,(y,y))"), "grouping"),
  (one "let k (x : 'a) x = x", "duplicate parameter"),
  (one "let k (x : 'a) y = if x then y else y", "inconsistent type constraints"),
  (one "let k (x : 'a) y = y y", "inconsistent type constraints"),
  (one "let ignore x = true let k (x : 'a) y = ignore []", "ambiguous hidden"),
  (one "val k : forall 'a 'b. 'a -> 'b -> 'b let k (x : 'a) y = x", "type mismatch"),
  (grouped "let id x = x val bad : bool * bool * bool -> bool * (bool * bool) let bad = id", "tuple grouping"),
  (grouped "let first x y = if true then x else y
    val bad : bool * bool * bool let bad = first P.copy P.y", "tuple grouping"),
  (grouped "let id x = x let bad = ((id P.y) : bool * bool * bool)", "tuple grouping"),
  (grouped "let inferred = P.y let bad = (inferred : bool * bool * bool)", "tuple grouping"),
  (grouped "let inferred = P.y val bad : bool * bool * bool let bad = inferred", "tuple grouping"),
  (grouped "let id x = x val z : bool -> bool * bool * bool let z b = id P.y", "tuple grouping"),
  (grouped "let z = ([P.copy; P.y] : list (bool * bool * bool))", "tuple grouping"),
  (grouped "val z : bool * (bool * bool) let z = P.copy", "tuple grouping"),
  (grouped "let z = (P.y : bool * bool * bool)", "tuple grouping"),
  (grouped "assert bad : P.use true P.y", "tuple grouping"),
  (grouped "let bad = P.use true (P.give false)", "tuple grouping"),
  (grouped "val bad : bool * bool * bool -> bool
      let bad (p : bool * (bool * bool)) = true", "tuple grouping"),
  (grouped "val bad : bool * bool * bool -> bool
      let bad p = let p = P.y in P.use true p", "tuple grouping"),
  (grouped "val z : list (bool * bool * bool) let z = [P.y]", "tuple grouping"),
  (grouped "val z : bool * (bool * bool * bool) let z = (true,P.y)", "tuple grouping"),
  (grouped "let bad = if true then P.y else P.copy", "tuple grouping"),
  (one "let k (x:'a) (y:'b) = (x : 'b)", "type mismatch"),
  (one "let k (x:'a) = if x then true else false", "type mismatch"),
  (one "let k = let xs = ([] : list 'a) in true", "ambiguous annotation"),
  (one "val k : forall 'a. 'a -> 'a let k (x:'b) = x", "unbound type variable"),
  (one "val k : bool * bool * bool let k = (true,(false,true))", "tuple arity mismatch"),
  (one "let k = ((true,false,true) : bool * (bool * bool))", "tuple arity mismatch"),
  (one "val f : bool -> list (bool * bool * bool) let f x = [(x,(x,x))]", "tuple arity mismatch"),
  ([("b.lem", "import A assert p : y"), base], "unbound value"),
  ([("b.lem", "import A import A.M"), base], "unknown module"),
  ([("b.lem", "include import A.N assert p : y"), base], "unknown module"),
  ([("c.lem", "import B assert p : B.x"), ("b.lem", "open import A"), base], "unbound value"),
  ([("a.lem", "import B"), ("b.lem", "import A")], "cyclic"),
  (one "import Missing", "missing dependency"),
  (one "val x : bool let x = []", "requires a list type"),
  (one "val x : bool let x = x", "no preceding definition"),
  (one "let x = true let x = false", "duplicate active"),
  (one "module N = struct module M = struct let x = true end end open N M", "unknown module"),
  (one "let x = true module M = struct let y = x end assert inherited : M.x", "unbound value"),
  ([base, ("b.lem", "module M = struct import A end")], "unknown module"),
  -- The imported path resolves to the local alias, not the scheduled file.
  ([base, ("d.lem", "let x = false"), ("b.lem", "import D module A = D import A"),
    ("c.lem", "import B assert p : A.x")], "unbound module"),
  (one "module M = struct let x = true end module M = M", "duplicate module"),
  (one "assert l : true module A = struct assert l : false end", "duplicate claim"),
  (one "assert bad : true false", "non-function"),
  (one "let xs = true :: []", "unbound value"),
  (one "val n : nat let n = 17", "Num.Numeral"),
  (one "val f : forall 'a. 'a -> 'a let f x = true", "type mismatch"),
  (one (poly ++ " let f = (id : bool -> nat)"), "inconsistent type instance"),
  (one "val f : 'a -> 'a let f x = x", "unbound type variable")]

#guard rejected.all fun (ss, why) => fails ss why

-- Refuse undeclared dependencies, leaks from child scopes and collisions.
#guard fails [base, ("b.lem", "assert q : A.x")] "unbound module"
#guard fails [base, ("b.lem", "import A"), ("c.lem", "import B assert p : B.A.x")] "unbound module"
#guard (values [("b.lem", "import A include import A.N assert p : y"), base]).toOption ==
  some [(["B", "p"], true)]
#guard fails [base, ("b.lem", "open import A let {ocaml} x = false assert p : x")] "no preceding"
#guard fails [base, ("b.lem", "import A assert q : let A = true in A.x")] "field projection"
#guard fails [base, ("b.lem", "import A let A = true assert q : A.x")] "field projection"
#guard fails [base, ("dir/A.lem", "let x = false")] "duplicate file module"
#guard fails [("a.b.lem", "let x = true")] "invalid Lem module filename"
#guard fails (one "module M = struct let x = true end assert q : x") "unbound value"
#guard fails (one "val x : bool module M = struct let x = true end") "no active definition"
#guard fails (one "let x = true val y [`x`] : bool let y = false") "ASCII alias"
#guard fails (one "val x [`bad.name`] : bool let x = false") "ASCII alias"
#guard fails (one (poly ++ " let same = false")) "ASCII alias"
#guard fails (one "assert {ocaml} p : true assert p : true") "duplicate claim"
#guard fails (one "let {hol} x = true let non_exec x = false") "duplicate active"
#guard fails (one "val x : bool val x : bool let x = true") "duplicate or late"
#guard fails (one "val f : forall 'a 'a. 'a -> 'a let f x = x") "duplicate quantified"
#guard (values (one (poly ++ " assert implicit : id true"))).toOption ==
  some [(["Test", "yes"], true), (["Test", "implicit"], true)]
#guard fails (one "let f (x:bool) (x:bool) = x") "duplicate parameter"
#guard fails (one "let f (x:bool) = x assert p : f [true]") "type mismatch"

-- Fresh instances within a single body, including a generalized empty list.
#guard (values (one "let id x = x let empty = []
  let both x y = (id x, id y)
  val test : bool * list (list bool) let test = both true [empty]
  val wrapped : forall 'a. 'a -> 'a let wrapped x = id x
  assert mixed : wrapped (true : bool)")).toOption == some [(["Test", "mixed"], true)]
#guard fails (one "let loop x = x x") "inconsistent type constraints"
#guard fails (one "let k x = true let bad = k []") "ambiguous hidden type"
#guard fails (one "let id x = x let bad = (id : bool -> nat)") "inconsistent type instance"
#guard fails (one "let id x = x assert bad : id (true : nat)") "type mismatch"
#guard fails (one "let bad = let id = fun x -> x in (id true, id [true])") "inconsistent"
-- A bare alias retains the registered scheme. A compound use still
-- cannot infer its hidden argument from the result alone.
#guard (values (one "val phantom : forall 'a. bool let phantom = true let alias = phantom")).isOk
#guard fails (one "val phantom : forall 'a. bool let phantom = true let bad = (phantom, true)") "ambiguous"
#guard fails (one "let f x x = x") "duplicate parameter"
#guard fails (one "let id x = x assert bad : let id = false in id true") "non-function"

-- An active unsupported form fails at the source span, even if unused.
#guard fails (one "let rec f x = f x") "recursive"
#guard fails (one "type t = | A") "type declaration"
#guard fails (one "indreln [r : bool] c : forall. true ==> r") "inductive relation"
#guard fails (one "val f : forall 'a. C 'a => 'a -> 'a") "constrained"
#guard fails (one "lemma p : forall x . x") "quantifier"
#guard fails (one "let x = match true with true -> false end") "pattern match"
#guard fails (one "declare hol target_rep function f = `untrusted`") "backend directive"
#guard fails (one "assert bad : `true`") "backend expression"
#guard match linkSources .hol (one "let x = true\nassert bad : free") with
  | .error e => e.span.start.file == "test.lem" && e.span.start.line == 2 &&
      e.span.start.column == 14 && e.span.stop.column == 18
  | .ok _ => false

-- Each claim introduces a new rigid scope. Unrestricted leading
-- universals of logical claims can also infer independent parameters.
private def scopes := one "let ignore x y = true
theorem distinct : (begin (forall x y. ignore x y) end)
lemma shared : (ignore : list 'a -> list 'a -> bool) ([] : list 'a) ([] : list 'a)
lemma separate : (ignore : list 'b -> list 'a -> bool) ([] : list 'b) ([] : list 'a)
assert concrete : true"

#guard match linkSources .hol scopes with
  | .error _ => false
  | .ok b =>
    let d := b.development
    match d.obligations with
    | [a, b, c, e] => a.body.params.length == 2 && a.body.locals == ["x", "y"] &&
      b.body.params == ["a"] && c.body.params == ["b", "a"] && e.body.params.isEmpty &&
      d.claims.map Claim.key == [["Test", "concrete"]]
    | _ => false

#guard ((linkSources .ocaml scopes).map fun b =>
  b.development.obligations.map Obligation.key).toOption == some [["Test", "concrete"]]

#guard ((linkSources .hol (one "assert p : let xs = ([] : list 'a) in true")).map fun b =>
  b.development.obligations.map fun c => c.body.params).toOption == some [["a"]]

#guard fails (one "lemma p : forall x x. true") "duplicate"
#guard ["lemma p : forall x. missing x", "lemma p : forall x. [x]",
        "lemma p : forall x. x x", "lemma p : (true : 'a)",
        "let ignore x y = true lemma p : forall x. ignore x []",
        "let ignore x = true lemma p : (exists x. ignore x)",
        "let ignore x = true lemma p : (forall (x MEM []). ignore x)"].all
  fun text => !(linkSources .hol (one text)).isOk

-- A scheme can inform the proposed domains even when a hook owns
-- the expression. A refusal at the rigid matrix must be final.
private def refusesMatrix : Bool :=
  let r : Rules := {target := .hol}
  let hooks : Hooks (some r) .unit := {expression := fun _ _ _ _ ps _ ls _ e _ =>
    if !ps.isEmpty && !ls.isEmpty then some (reject e.span "matrix refused") else none}
  match linkSourcesWith r .unit hooks (one "let ok x = true lemma p : (forall v. ok v)") with
  | .error e => e.message == "matrix refused"
  | .ok _ => false

#guard refusesMatrix

-- A successful constraint solution cannot replace the final source check.
private def refusesFormals : Bool :=
  let r : Rules := {target := .hol}
  let hooks : Hooks (some r) .unit := {
    expression := fun _ _ _ _ ps _ _ _ e _ =>
      if ps == ["a", "#0"] then some (reject e.span "formal refused") else none}
  match linkSourcesWith r .unit hooks (one "let k (x : 'a) y = x") with
  | .error e => e.message == "formal refused"
  | .ok _ => false

#guard refusesFormals

end Silmaril.Logic.Lem.Elaboration.Tests
