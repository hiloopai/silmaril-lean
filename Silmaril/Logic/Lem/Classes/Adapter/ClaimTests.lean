module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Dictionary premises of parsed logical claims

The claim sites and signatures use the List, Relation and Map library
at reMs Lem 3802cb04 (NOTICES/Lem/LICENSE). The small instances
deliberately give different answers to distinguish selection from truth.
-/

namespace Silmaril.Logic.Lem.Classes.Adapter.ClaimTests

private def basics := "
class (Eq 'a)
  val (=) [`isEqual`] : 'a -> 'a -> bool
end
type ordering = LT | EQ | GT
class (SetType 'a)
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
instance forall 'a 'b. SetType 'a, SetType 'b => (SetType ('a * 'b))
  let setElemCompare x y = EQ
end
"

private def list := "
open import Basic_classes
instance forall 'a. Eq 'a => (Eq (list 'a))
  let (=) xs ys = true
end
val concat : forall 'a. list (list 'a) -> list 'a
let concat xs = []
lemma concat_emp_thm: (concat [] = [])
"

private def rel := "
open import Basic_classes
instance forall 'a. SetType 'a => (Eq (set 'a))
  let (=) x y = true
end
type rel_set 'a 'b = set ('a * 'b)
type rel 'a 'b = rel_set 'a 'b
val relToSet : forall 'a 'b. SetType 'a, SetType 'b => rel 'a 'b -> rel_set 'a 'b
val relFromSet : forall 'a 'b. SetType 'a, SetType 'b => rel_set 'a 'b -> rel 'a 'b
let inline relToSet s = s
let inline relFromSet r = r
lemma relToSet_inv: (forall r. relFromSet (relToSet r) = r)
"

private def maybe := "
open import Basic_classes
type maybe 'a = Nothing | Just of 'a
instance forall 'a. Eq 'a => (Eq (maybe 'a))
  let (=) x y = true
end
"

private def map := "
open import Basic_classes Maybe
type map 'k 'v
class ( MapKeyType 'a )
  val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering
end
val lookup : forall 'k 'v. MapKeyType 'k => 'k -> map 'k 'v -> maybe 'v
val empty : forall 'k 'v. MapKeyType 'k => map 'k 'v
lemma lookup_empty : (forall k. lookup k empty = Nothing)
"

private def more := "
open import List Basic_classes
class (Different 'a)
  val query : 'a -> bool
end
lemma earlier: Basic_classes.isEqual (concat []) []
instance forall 'a. Different 'a => (Eq (list 'a))
  let (=) x y = false
end
lemma later: (concat [] = [])
lemma shadow: (forall query. query = query)
let both x = query x
lemma inferred: (forall v. both v)
"

-- One assignment to distinguish the two factories. This is not a
-- decision procedure for the universally quantified obligations.
private def sample {w} (c : Elaboration.Obligation w) : Option Bool :=
  match c.body with
  | .schema _ ds _ _ t =>
    letI := c.origin.types
    let δ : Core.TyEnv ds.params.length := fun _ => ⟨Bool, false⟩
    some (t.term.eval c.origin.runtime δ fun i => ((ds.ctx i).denote δ).point)
  | .concrete _ => none

private def eq0 := "#dictionary:13:Basic_classes2:Eq:0"
private def diff := "#dictionary:4:More9:Different:0"

private def selected (t : Surface.Target) : Bool :=
  let src := [("basic_classes.lem", basics), ("list.lem", list), ("more.lem", more)]
  match Standard.linkSources t src with
  | .error _ => false
  | .ok d =>
    let os := d.development.obligations
    d.development.claims.isEmpty &&
      os.all (fun c => c.body.params.length == 1 && c.body.usesInputs) &&
      os.map (·.body.locals) == [[eq0], [eq0], [diff], [eq0, "query"], [diff, "v"]] &&
      os.map sample == [some true, some true, some false, some false, some false]

private def collections (t : Surface.Target) : Bool :=
  let src := [("basic_classes.lem", basics), ("relation.lem", rel), ("maybe.lem", maybe), ("map.lem", map)]
  match Standard.linkSources t src with
  | .error _ => false
  | .ok d =>
    let os := d.development.obligations
    d.development.claims.isEmpty &&
      os.all (fun c => c.body.params.length == 2 && c.body.usesInputs) &&
      os.map Elaboration.Obligation.key == [["Relation", "relToSet_inv"], ["Map", "lookup_empty"]] &&
      os.map (·.body.locals) == [
        ["#dictionary:13:Basic_classes7:SetType:0", "#dictionary:13:Basic_classes7:SetType:1", "r"],
        ["#dictionary:13:Basic_classes2:Eq:1", "#dictionary:3:Map10:MapKeyType:0", "k"]]

private def invalid := [
  "assert bad: concat [] = []", "lemma bad: concat [] = true",
  "lemma bad: forall k k. concat [] = []", "lemma bad: concat [] = missing",
  "let drop x y = x lemma bad: drop [] [] = []"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  selected t && collections t && invalid.all fun src =>
    !(Standard.linkSources t [("basic_classes.lem", basics), ("list.lem", list ++ src)]).isOk

-- Original relation.lem:168 and a prefix variant. The fixture deliberately
-- changes the connective to distinguish resynthesis from built-in conjunction.
private def composition := "
val relEmpty : forall 'a 'b. SetType 'a, SetType 'b => rel 'a 'b
let inline relEmpty = relFromSet {}
val relComp : forall 'a 'b 'c. SetType 'a, SetType 'b, SetType 'c, Eq 'a, Eq 'b => rel 'a 'b -> rel 'b 'c -> rel 'a 'c
let relComp r1 r2 = relEmpty
let (&&) x y = if x then (if y then false else true) else false
let neg x = if x then false else true
lemma rel_comp_3 : (forall r. (relComp r relEmpty = relEmpty) && (relComp relEmpty r = relEmpty))
lemma prefix : forall r. neg ((&&) (isEqual (relComp r relEmpty) relEmpty) (relComp relEmpty r = relEmpty))
"

-- Only relComp takes three type arguments here. Check both occurrences
-- in the installed term, including the two positions shared through r.
private def compositions {F : Core.Fragment} : {n d : Nat} → Core.Linked F n d → List (List (Option Nat))
  | _, _, .global r =>
    if r.scheme.arity == 3 then
      [(List.ofFn r.args).map (fun a => match a with | .param i => some i.val | _ => none)]
    else []
  | _, _, .app f x => compositions f ++ compositions x
  | _, _, .lam _ x => compositions x
  | _, _, _ => []

private def jointScope (t : Surface.Target) : Bool :=
  let src := [("basic_classes.lem", basics), ("relation.lem", rel ++ composition)]
  match Standard.linkSources t src with
  | .error _ => false
  | .ok d =>
    let os := d.development.obligations.drop 1
    let set := "#dictionary:13:Basic_classes7:SetType:"
    let eq := "#dictionary:13:Basic_classes2:Eq:"
    os.map (·.key) == [["Relation","rel_comp_3"], ["Relation","prefix"]] &&
      os.map sample == [some false, some true] &&
      os.all (fun c => match c.body with
        | .concrete _ => false
        | .schema ls ds _ _ m =>
          ds.params.length == 4 && decide ds.params.Nodup && c.body.usesInputs &&
          ls == [set ++ "0", set ++ "2", set ++ "1", eq0, eq ++ "1", set ++ "3", eq ++ "3", "r"] &&
          compositions m.term.erase == [[some 0, some 1, some 2], [some 3, some 0, some 1]]) &&
      ["assert bad : (relEmpty = relEmpty) && (relEmpty = relEmpty)",
       "lemma bad : forall r r. (relComp r relEmpty = relEmpty) && (relComp relEmpty r = relEmpty)",
       "lemma bad : forall r. (relComp r relEmpty = relEmpty) && (relComp relEmpty r = true)",
       "let drop x y = x lemma bad : (relEmpty = relEmpty) && (drop relEmpty [] = relEmpty)"].all fun bad =>
        let f := "open import Basic_classes Relation " ++ bad
        (Surface.parseFileNamed "bad.lem" f).isOk && !(Standard.linkSources t (src ++ [("bad.lem", f)])).isOk

#guard [Surface.Target.hol, .isabelle].all jointScope

-- In relation.lem:290 the result element type is absent from s.
private def image := "
instance (SetType bool) let setElemCompare x y = EQ end
instance (Eq bool) let (=) x y = true end
val relApply : forall 'a 'b. SetType 'a, SetType 'b, Eq 'a => rel 'a 'b -> set 'a -> set 'b
let relApply r s = {}
lemma rel_apply_empty: forall s. relApply relEmpty s = {}
lemma repeat : forall s. relApply relEmpty {true; s; true} = {}
"

private def imageScope (t : Surface.Target) : Bool :=
  let src := [("basic_classes.lem", basics), ("relation.lem", rel ++ composition ++ image)]
  match Standard.linkSources t src with
  | .error _ => false
  | .ok d =>
    let os := d.development.obligations.drop 3
    let set := "#dictionary:13:Basic_classes7:SetType:"
    os.map (·.key) == [["Relation","rel_apply_empty"], ["Relation","repeat"]] &&
      os.map (·.body.params.length) == [2, 1] &&
      os.map (·.body.locals) == [[set ++ "1", set ++ "0", eq0, "s"], [set ++ "0", "s"]] &&
      os.all (fun c => c.body.usesInputs && sample c == some true) &&
      !(Standard.linkSources t (src ++ [("bad.lem",
        "open import Basic_classes Relation lemma bad : forall s. relApply relEmpty {s; missing} = {}")])).isOk

#guard [Surface.Target.hol, .isabelle].all imageScope

-- The index has a rigid nat domain. Its two uses determine the
-- outer binders even though the inner quantifier hides the result.
private def indexed := "
open import Basic_classes List Maybe
instance forall 'a 'b. Eq 'a, Eq 'b => (Eq ('a * 'b))
  let (=) x y = false
end
val (<->) : bool -> bool -> bool
let (<->) x y = if x then y else if y then false else true
val dest_init : forall 'a. list 'a -> maybe (list 'a * 'a)
let dest_init l = Nothing
val index : forall 'a. list 'a -> nat -> maybe 'a
let index l n = Nothing
val (++) : forall 'a. list 'a -> list 'a -> list 'a
let (++) xs ys = ys
val isPrefixOf : forall 'a. Eq 'a => list 'a -> list 'a -> bool
let isPrefixOf xs ys = xs = ys
lemma dest_init_nil : (dest_init [] = Nothing)
"

private def indexEq := "(forall l1 l2. ((forall n. index l1 n = index l2 n) <-> (l1 = l2)))"

private def prefixAlt := "forall l1 l2. isPrefixOf l1 l2 <-> (exists l3. l2 = (l1 ++ l3))"

private def inputs {w} (site : Elaboration.Obligation w) (text : String) :
    Option Elaboration.ClauseInputs := do
  let f ← (Surface.parseFileNamed "index.lem" ("lemma p: " ++ text)).toOption
  let [⟨_, .claim _ _ _ e⟩] := f.decls | none
  let (bs, body) ← Elaboration.leadingUniversal e.val
  Elaboration.universalInputs site.origin site.scope 256 ⟨e.span, .quant true bs body⟩

private def indexedScope (t : Surface.Target) : Bool :=
  let src := [("basic_classes.lem", basics), ("list.lem", list), ("maybe.lem", maybe), ("probe.lem", indexed)]
  match Standard.linkSources t src with
  | .error _ => false
  | .ok d => Id.run do
    let some site := d.development.obligations.getLast? | return false
    unless site.key == ["Probe","dest_init_nil"] && site.body.params.length == 1 &&
      site.body.locals == [eq0] && site.body.usesInputs do return false
    let shadow := "forall l1 l2. ((exists n l1. index l1 n = index l2 n) <-> (l1 = l2))"
    for claim in [indexEq, prefixAlt, shadow] do
      let some c := inputs site claim | return false
      unless c.params.length == 1 do return false
      let σ := fun (_ : Fin c.params.length) => Core.Ty.param (0 : Fin 1)
      let a : Core.Ty 1 := .list (.param 0)
      unless c.types.map (Core.Ty.subst σ) == [a, a] do return false
      let some ds := c.extra σ | return false
      -- Both occurrences require equality on the same list payload.
      unless ds.map Prod.fst == [eq0, eq0] do return false
    for bad in ["exists l. l = l",
                "forall xs. forall n n. index xs n = Nothing",
                "forall xs. forall Nothing. index xs Nothing = Nothing",
                "forall xs. forall n. index xs n",
                "forall xs. forall n. index xs missing = Nothing"] do
      unless (Surface.parseFileNamed "index.lem" ("lemma p: " ++ bad)).isOk do return false
      if (inputs site bad).isSome then return false
    -- The inference symbol cannot replace the real full quantifier.
    let decl := "open import Basic_classes Probe lemma index_list_eq : " ++ indexEq
    match Standard.linkSources t (src ++ [("checks.lem", decl)]) with
    | .ok _ => return false
    | .error e => return e.message == "full quantification is unavailable at this type"

#guard [Surface.Target.hol, .isabelle].all indexedScope

private def member := "
let not x = if x then false else true
val member : forall 'k 'v. MapKeyType 'k, SetType 'k, Eq 'k => 'k -> map 'k 'v -> bool
let inline member k m = k = k
lemma member_empty : (forall k. not (member k empty))
lemma bare : (forall k. member k empty)
"

-- Inspect the lowered term as well as the printed parameter count.
-- The empty map must retain two distinct parameters in their original positions.
private def mapInstance {F : Core.Fragment} : {n d : Nat} → Core.Linked F n d → Bool
  | _, _, .global r =>
    match r.type with
    | .arr _ (.named c _ args) =>
      c == Library.Collections.mapHead &&
        (List.ofFn args).map (fun a => match a with | .param i => some i.val | _ => none) == [some 0, some 1]
    | _ => false
  | _, _, .app f x => mapInstance f || mapInstance x
  | _, _, .lam _ t => mapInstance t
  | _, _, _ => false

private def memberScope (t : Surface.Target) : Bool :=
  let src := [("basic_classes.lem", basics), ("maybe.lem", maybe), ("map.lem", map ++ member)]
  let imported := "open import Map lemma use : (forall k. not (not (member k Map.empty)))"
  match Standard.linkSources t (src ++ [("checks.lem", imported)]) with
  | .error _ => false
  | .ok d =>
    let os := d.development.obligations.drop 1
    os.map (·.key) == [["Map","member_empty"],["Map","bare"],["Checks","use"]] &&
      os.all (fun c => match c.body with
        | .concrete _ => false
        | .schema ls ds _ _ m =>
          ds.params.length == 2 && c.body.usesInputs && mapInstance m.term.erase &&
            ls == ["#dictionary:3:Map10:MapKeyType:0","#dictionary:13:Basic_classes7:SetType:0",eq0,"k"]) &&
      ["assert bad : not (member true empty)", "lemma bad : forall k. member k missing",
       "let forget a b = true lemma bad : forall k. forget [] (member k empty)"].all fun bad =>
        !(Standard.linkSources t (src ++ [("checks.lem", "open import Map " ++ bad)])).isOk

#guard [Surface.Target.hol, .isabelle].all memberScope

private def num := "
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
"

private def split := "
open import Num Basic_classes List
instance (Eq nat) let (=) x y = true end
val (++) : forall 'a. list 'a -> list 'a -> list 'a
let (++) xs ys = ys
let (||) x y = if x then true else y
let (&&) x y = if x then y else false
val length : forall 'a. list 'a -> nat
let length xs = 0
val null : forall 'a. list 'a -> bool
let null xs = true
val splitAt : forall 'a. nat -> list 'a -> (list 'a * list 'a)
let splitAt n xs = ([], xs)
lemma site : true
"

private def splitScope (t : Surface.Target) : Bool :=
  let src := [("num.lem", num), ("basic_classes.lem", basics), ("list.lem", list), ("split.lem", split)]
  match Standard.linkSources t src with
  | .error _ => false
  | .ok d => Id.run do
    let some site := d.development.obligations.getLast? | return false
    let bind := "forall n xs. let (xs1,xs2) = splitAt n xs in "
    for (text, expected) in [(bind ++ "(xs = xs1 ++ xs2)", [eq0]),
        (bind ++ "((length xs1 = n) || ((length xs1 = length xs) && null xs2))", []),
        ("forall n xs. let (xs,n) = (n,xs) in (length n = xs)", [])] do
      let some c := inputs site text | return false
      unless c.params.length == 1 do return false
      let σ := fun (_ : Fin c.params.length) => Core.Ty.param (0 : Fin 1)
      unless c.types.map (Core.Ty.subst σ) == [.nat, .list (.param 0)] do return false
      let some ds := c.extra σ | return false
      unless ds.map Prod.fst == expected do return false
    for bad in [bind ++ "xs1", bind ++ "xs = missing",
                "forall n xs. let (x,x) = splitAt n xs in x = xs",
                "forall n xs. let (x,y) = null xs in x = y"] do
      unless (Surface.parseFileNamed "bad.lem" ("lemma p: " ++ bad)).isOk do return false
      if (inputs site bad).isSome then return false
    return true

#guard [Surface.Target.hol, .isabelle].all splitScope

-- A flat triple and a right-nested pair have the same Core carrier.
example : (Elaboration.pairLetInputs (n := 0)
    (fun i => if i.val = 1 then .prod .bool .bool else .nat)).isNone := by decide +kernel

-- A generic client cannot add unused premises or impersonate a
-- source binder. Conflicting types for one private name are rejected.
private def malformed (bad : Elaboration.ClaimInputs ⟨1, .arr (.param 0) .bool⟩) : String :=
  let r : Elaboration.Rules := {target := .hol, claimScheme := fun _ _ _ _ _ => some ⟨_, @bad⟩}
  let src := [("p.lem", "let ok x = true lemma p : (forall v. ok v)")]
  match Elaboration.linkSourcesWith r .unit {} src with
  | .error e => e.message
  | .ok _ => "accepted"

#guard malformed (fun _ => some [(eq0, .bool)]) == "unused claim dictionary input"
#guard malformed (fun _ => some [("v", .bool)]) == "invalid claim dictionary inputs"
#guard malformed (fun _ => some [(eq0, .bool), (eq0, .nat)]) == "invalid claim dictionary inputs"
#guard malformed (fun _ => none) == "unresolved claim dictionary inputs"

-- An erased prefix cannot identify the class or the parameter position.
private def signature (cls : String) (i : Fin 2) : Qualified :=
  ⟨⟨2, .arr (.param 0) (.param 1)⟩, [⟨⟨[cls], [], false⟩, i⟩]⟩

private def info (q : Qualified) : Inventory :=
  (Inventory.add {} (.specification ["M","f"] (["x","y"], signature "C" 0))).add (.definition ["M","f"] q)

example : (signature "C" 0).lower = (signature "D" 1).lower := rfl
example : (frozen (info (signature "C" 1)) ["M","f"] (signature "C" 0).lower).isNone := by decide +kernel
example : (frozen (info (signature "D" 0)) ["M","f"] (signature "C" 0).lower).isNone := by decide +kernel
example : (frozen (info (signature "C" 0)) ["N","f"] (signature "C" 0).lower).isNone := by decide +kernel
example : (frozen (info (signature "C" 0)) ["M","f"] (signature "C" 0).plain).isNone := by decide +kernel

end Silmaril.Logic.Lem.Classes.Adapter.ClaimTests
