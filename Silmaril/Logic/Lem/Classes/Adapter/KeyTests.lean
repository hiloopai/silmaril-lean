module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Signed imports, local shadowing and constrained tuple domains -/

namespace Silmaril.Logic.Lem.Classes.Adapter.KeyTests

private def source := "
class (Tag 'a)
  val tag [`which`] : 'a -> bool
  val readTag : (bool * bool * 'a) -> bool
end
instance forall 'a 'b. (Tag ('a * 'b))
  let tag x = false
  let readTag x = false
end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c))
  let tag x = true
  let readTag x = true
end
val group [`score`] : forall 'a. Tag 'a => ('a * bool * 'a) -> bool
let group (x, b, y) = tag x

val nested : bool * (bool * bool)
let nested = (true,(true,true))
val flat : bool * bool * bool
let flat = (true,true,true)

val use : (bool * (bool * bool)) -> bool
let use x = which x
val ret : bool -> (bool * bool * bool)
let ret b = (b,b,b)
let id x = x

val signed [`withTriple`] : forall 'a. Tag 'a => 'a -> (bool * bool * bool) -> bool
let signed x y = if tag x then tag y else false
class (Fixed 'a)
  val fixed : 'a -> (bool * bool * bool) -> bool
end
instance (Fixed bool)
  let fixed x y = tag y
end
val forward : forall 'a. Tag 'a => 'a -> 'a
let forward x = if tag x then x else x

val via : forall 'a 'b 'c. ('a -> bool) -> ('a * 'b * 'c) -> bool
let via f (x,y,z) = f x
class (Head 'a) val headTag : 'a -> bool end
instance forall 'a 'b 'c. Tag 'a => (Head ('a * 'b * 'c))
  let headTag = via tag
end
"

private def run (t : Surface.Target) (extra : String) : Elaboration.Check (List Bool) :=
  (Standard.linkSources t [("t.lem", source), ("u.lem", "open import T " ++ extra)]).map
    fun d => d.development.claims.map Elaboration.Claim.run

private def calls := "
assert a : tag flat
assert b : which T.nested
assert c : readTag (true,true,flat)
assert d : readTag (true,true,nested)
assert e : score (flat,true,flat)
assert f : group (nested,true,nested)
assert g : use nested
assert h : which (ret true)
assert i : let x = flat in let x = nested in which x
assert j : tag (nested : bool * (bool * bool))
assert k : which (id nested)
assert l : tag (id (true,true,true))
assert m : tag (if true then nested else nested)
assert n : withTriple flat flat
assert o : signed nested flat
assert p : fixed false flat
assert q : tag (forward nested)
assert r : tag (forward flat)
assert s : headTag (flat,true,true)
assert t : headTag (nested,true,true)
assert u : use (forward nested)
assert v : tag (id (forward flat))
"

private def conflicts := [
  "score (flat,true,nested)",
  "readTag (true,(true,nested))",
  "which (nested : bool * bool * bool)",
  "which ((ret true) : bool * (bool * bool))",
  "which (if true then flat else nested)",
  "tag ((true,(true,true)) : bool * bool * bool)",
  "tag ((id (true,(true,true))) : bool * bool * bool)",
  "tag ((id nested) : bool * bool * bool)",
  "let x = nested in tag (x : bool * bool * bool)",
  "let x = id nested in tag (x : bool * bool * bool)",
  "withTriple flat nested",
  "use (forward flat)",
  "use (if tag nested then flat else flat)",
  "if tag (true,true) then use flat else true",
  "fixed true nested",
  "tag ((forward nested) : bool * bool * bool)"]

private def badJobs := [
  "val bad : forall 'a. Tag 'a => 'a -> (bool * bool * bool) -> bool let bad x y = if tag x then use y else false",
  "let bad x = if tag x then use flat else false",
  "val bad : forall 'a. Tag 'a => 'a -> bool let bad x = signed x nested",
  "val bad : forall 'a. Tag 'a => 'a -> (bool * (bool * bool)) -> bool let bad = signed",
  "let inferred = nested assert wrong : tag (inferred : bool * bool * bool)",
  "val wrong : bool * bool * bool let wrong = id nested assert result : tag wrong",
  "val wrong : bool * bool * bool let wrong = let x = nested in x assert result : tag wrong",
  "val wrong : forall 'a. Tag 'a => 'a -> (bool * bool * bool) let wrong x = nested",
  "class (Emit 'a) val emit : 'a -> (bool * bool * bool) end instance (Emit bool) let emit x = nested end"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t calls).toOption == some [true,false,true,false,true,false,false,true,false,false,false,true,false,true,false,true,false,true,true,false,false,true] &&
  conflicts.all (fun c => !(run t ("assert bad : " ++ c)).isOk) &&
  badJobs.all fun job => !(run t job).isOk

namespace HigherOrder

-- The two functions have the same Core carrier. The source domain
-- selects different dictionaries, even through an import and alias.
private def source := "
class (Tag 'a) val tag [`which`] : 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let tag t = false end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag t = true end
val sameType : forall 'a. Tag 'a => ('a * 'a) -> bool
let sameType (x,_) = tag x
type flat = bool * bool * bool
type nest = bool * (bool * bool)
type tree = Leaf of (flat -> bool) | Node of (nest -> bool)
val read : tree -> bool
let read t = match t with
  | Leaf p -> p (true,true,true)
  | Node p -> p (true,(true,true))
end
type repeated = Same of (flat * flat -> bool) | Different of (flat * nest -> bool)
val pick : forall 'a 'b 'c. Tag 'a, Tag 'c => ('a * 'b * 'c) -> bool
let pick (x,_,z) = if tag x then false else tag z
type both = Left of (flat * bool * nest -> bool) | Right of (nest * bool * flat -> bool)
val readBoth : both -> bool
let readBoth v = match v with
  | Left p -> p ((true,true,true),true,(true,(true,true)))
  | Right p -> p ((true,(true,true)),true,(true,true,true))
end
"

private def client := "
open import Source
let one = Leaf (Source.tag)
let two = Node which
let three = Same sameType
val shadow : (flat -> bool) -> tree
let shadow tag = Leaf tag
let first = read one
let second = read two
let third = read (shadow (fun (x : flat) -> false))
let fourth = readBoth (Left pick)
let fifth = readBoth (Right pick)
"

private def run (t : Surface.Target) (extra : String) : Elaboration.Check (List Bool) :=
  (Standard.linkSources t [("source.lem", source), ("client.lem", client ++ extra)]).map
    fun b => b.development.claims.map Elaboration.Claim.run

private def rejects (t : Surface.Target) (extra expected : String) : Bool :=
  match run t extra with
  | .error e => e.message == expected
  | .ok _ => false

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t "assert a : first assert b : second assert c : third assert d : fourth assert e : fifth").toOption == some [true,false,false,false,true] &&
  rejects t "class (Missing 'a) val absent : 'a -> bool end assert bad : read (Leaf absent)"
    "missing dictionary for source tuple grouping" &&
  rejects t "let bad = Different sameType" "conflicting source grouping for overloaded operand" &&
  rejects t "val bad : (nest -> bool) -> tree let bad tag = Leaf tag" "conflicting source tuple grouping"

end HigherOrder
end Silmaril.Logic.Lem.Classes.Adapter.KeyTests
