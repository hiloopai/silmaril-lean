module

import Silmaril.Logic.Lem.NameRestriction.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Name sections, binders and imports at the Standard entry points -/

namespace Silmaril.Logic.Lem.NameRestriction
open Elaboration Core

-- A rejected parameter cannot be justified by picking a different lowering
-- of the body. Only the actual lambda domain and the source name matter.
example {F : Fragment} {rs : Table} {ns : Namespace} {n} {a : Ty n}
    {p : Surface.Pattern} {name : Surface.Name} {annotation body rest} {u : Linked F n 1}
    (spell : simple p = some (name, annotation)) (bad : ¬Allowed rs a name.val) :
    ¬Safe rs ns [] Fin.elim0 (.lambda (p :: rest) body) (.lam a u) :=
  fun h => bad (h.lambda spell).1

private def typeDecl (re : String) : String := s!"type t [name = \"{re}\"] = | X"
private def use (x : String) : String := s!"val f : t -> t let f {x} = {x}"
private def sample (re x : String) : String := typeDecl re ++ "\n" ++ use x

private def error? (t : Surface.Target) (src : String) : Option String :=
  match Standard.linkSources t [("sample.lem", src)] with
  | .ok _ => none
  | .error err => some err.message

private def both (p : Surface.Target → Bool) := [Surface.Target.hol, .isabelle].all p

-- Matching starts at offset zero. A trailing optional repetition can
-- consume nothing, while a final dollar requires the entire identifier.
#guard both fun t =>
  [("", "y"), (".*", "y"), ("x", "xyz"), ("x$", "x"), ("x[0-9]*$", "x24"),
    ("nv*", "ny")].all fun (re, x) => (error? t (sample re x)).isNone

#guard both fun t =>
  [("x", "y"), ("x", "yx"), ("x$", "xyz"), ("x[0-9]*$", "xy")].all fun (re, x) =>
    (error? t (sample re x)).any (·.contains "is restricted")

#guard both fun t =>
  error? t (typeDecl "[a-c][0-9]") == some "unsupported variable name restriction" &&
  error? t "type r [name = \".*\"] = bool" == some "name restriction on a type abbreviation" &&
  error? t "type r [names = \".*\"] = | R" == some "expected a name restriction"

#guard both fun t =>
  [("[a-c]", "baby"), ("[a-c]$", "c"), ("[ab0-9_]+$", "a0_b"), ("[^a-c]", "xyz"),
    ("n[ab]?$", "n"), ("n[ab]?$", "nb"), ("[a-zA-Z0-9]+$", "xyzZ9")].all
      fun (re, x) => (error? t (sample re x)).isNone
#guard both fun t =>
  [("[a-c]", "d"), ("[a-c]$", "aa"), ("n[a-c]+$", "n"), ("[^a-c]", "c"),
    ("n[ab]?$", "nab")].all fun (re, x) => (error? t (sample re x)).any (·.contains "is restricted")
#guard ["[]", "[^]", "[z-a]", "[a-b-c]", "[abc", "[a-c][0-9]"].all fun re => (rule? re).isNone

-- The second restricted pattern in the pinned basic_type fixture.
private def t6 := ".+_ty$\\\\|ty[0-9 ']*$"

#guard both fun t =>
  ["a_ty", "ty", "ty4'"].all (fun x => (error? t (sample t6 x)).isNone) &&
  ["_ty", "ty_4", "other"].all (fun x => (error? t (sample t6 x)).any (·.contains "is restricted"))

-- The key is the normalized nominal head. A list has another head,
-- a top-level constant is not a binder, and local shadowing changes type.
#guard both fun t =>
  ["let other = X", "val f : list t -> list t let f ys = ys", "let f (xyz : t) = xyz",
    "val f : t -> bool let f x = let x = true in x", "let f = let xyz = X in xyz",
    "assert test : (fun xyz -> true) X", "lemma test : forall z. (fun x -> true) z"].all fun defn =>
    (error? t (typeDecl "x" ++ "\n" ++ defn)).isNone

#guard both fun t =>
  ["val f : t -> bool let f y = true", "let f = let y = X in true",
    "type u = t val f : u -> u let f y = y", "let f (y : t) = true",
    "assert test : (fun z -> true) X", "val f : t -> t -> bool let f x y = true"].all fun defn =>
    (error? t (typeDecl "x" ++ "\n" ++ defn)).any (·.contains "is restricted")

-- Check every compiled branch and unused constructor field. A sibling
-- that cannot see the declaration has no such restriction.
#guard both fun t =>
  (error? t (typeDecl "x" ++ " let f x = match x with X -> true end")).isNone &&
  (error? t (typeDecl "x" ++ " let f y = match y with X -> true end")).any (·.contains "is restricted") &&
  (Standard.linkSources t [("a.lem", typeDecl "x"),
    ("b.lem", "type t = | Y let f y = match y with Y -> true end")]).isOk

#guard both fun t =>
  let a := ("a.lem", "module N = struct " ++ typeDecl "x" ++ " end")
  let b := fun x => ("b.lem", "import A module M = A.N type t = M.t " ++ use x)
  (Standard.linkSources t [b "xyz", a]).isOk && !(Standard.linkSources t [b "y", a]).isOk

#guard both fun t =>
  match Standard.linkSources t [("a.lem", typeDecl "x"), ("mid.lem", "include import A")] with
  | .error _ => false
  | .ok prev =>
    let src := fun x => [("b.lem", "open import Mid " ++ use x)]
    (Standard.linkAfter prev (src "xyz")).isOk && !(Standard.linkAfter prev (src "y")).isOk

-- Preparing carriers for unrestricted text does not authorize bad binders
-- after changing the section on the same type.
#guard both fun t =>
  match Standard.linkSources t [("sample.lem", sample ".*" "y")] with
  | .error _ => false
  | .ok d =>
    match d.prepared.start [] with
    | .error _ => false
    | .ok prev =>
      (Standard.linkAfter prev [("sample.lem", sample "x" "xyz")]).isOk &&
      !(Standard.linkAfter prev [("sample.lem", sample "x" "y")]).isOk

-- The pinned compiler also checks the bad inactive body under -hol.
#guard both fun t =>
  let src := typeDecl "x" ++ " val f : t -> t let {hol} f x = x let {isabelle} f y = y"
  (error? t src).any (·.contains "is restricted")

private def casesWith (x : String) : List String := [
  "type u = | A | B of t val f : u -> bool let f v = match v with A -> true | B " ++ x ++ " -> false end",
  "type u = | A | B of t val f : u -> bool let f v = match v with _ -> true | B " ++ x ++ " -> false end",
  "type u = | B of t * bool val f : u -> bool let f v = match v with B " ++ x ++ " z -> z end",
  "type u = | B of t val f : u -> bool let f " ++ x ++ " = match " ++ x ++ " with B " ++ x ++
    " -> match " ++ x ++ " with X -> false end end",
  "module M = struct val f : t -> t let {isabelle} f " ++ x ++ " = " ++ x ++ " let {hol} f x = x end",
  "assert {isabelle} p : (fun " ++ x ++ " -> true) X",
  "let {hol} f (x : t) = x let {isabelle} f " ++ x ++ " = " ++ x,
  "let {isabelle} f (x : t) = x let {hol} f " ++ x ++ " = " ++ x]

#guard both fun t =>
  ((casesWith "xyz").all fun code => (error? t (typeDecl "x" ++ " " ++ code)).isNone) &&
  ((casesWith "y").all fun code => (error? t (typeDecl "x" ++ " " ++ code)).any (·.contains "is restricted"))

-- A permitted inactive claim contributes no additional obligation.
#guard both fun t =>
  let ss := [("sample.lem", typeDecl "x" ++ " assert {ocaml} p : (fun x -> true) X")]
  (Standard.linkSources t ss).toOption.any (·.development.obligations.isEmpty)

-- All occurrences of xyz have static type t, even through alias u.
-- Include unused and unreachable fields, wrappers and nested packed arguments.
private def nominal := typeDecl "x" ++ " type u = t type box = | Box of u "
private def adapted := [
  "let (xyz,ok) = (X,true)",
  "let (xyz,ok) = (if true then X else X,true)",
  "type r = <|slot : t|> let <|slot=xyz|> = <|slot=X|>",
  "type r = <|slot : u|> val f : r -> bool let f q = let <|slot=xyz|> = <|q with slot=X|> in true",
  "let (Box (xyz : u)) = Box X",
  "let f = let [xyz] = [X] in true",
  "val f : bool let f = let [(xyz : u);x2] = [X;X] in true",
  "type v = | A | B of t val f : bool let f = let B xyz = B X in true",
  "type v = | A | B of t val f : bool let f = let (B xyz) = B X in true",
  "val f : box -> bool let f = function _ -> true | Box xyz -> false end",
  "val f : box -> bool let f b = let (Box (xyz : t)) = b in true",
  "val f : box -> bool let f b = let Box xyz = b in true",
  "val f : box -> bool let f (Box (xyz : u)) = true",
  "val f : t * t -> u let f = function (X,xyz) -> xyz end",
  "val f : t -> t let f (_ as xyz) = xyz",
  "val f : bool -> box -> bool let f b (Box xyz) = b",
  "val f : t * bool -> bool let f = (fun (xyz,b) -> b : t * bool -> bool)",
  "val f : t -> t let f xyz = ((fun (x0,_) -> xyz) (X,false) : t)",
  "type r = <| slot : u ; active : bool |> val f : r -> bool let f <|slot=xyz;active=b|> = b",
  "val f : vector t 2 -> t let f [|xyz;_|] = xyz",
  "val f : list t -> t let f = function [] -> X | xyz :: _ -> xyz end",
  "val f : list t -> bool let f = function [xyz] -> true | _ -> false end",
  "val f : t * bool -> bool let f ((xyz,b) : u * bool) = b",
  "val f : t -> t let f x = match ((x : u) : t) with (xyz : u) -> xyz end"]

#guard both fun t => adapted.all fun e =>
  (error? t (nominal ++ e)).isNone &&
  error? t (nominal ++ e.replace "xyz" "y") == some "variable name y is restricted at Sample.t"

-- A selector can lose its entire argument. Reject initializers whose
-- embedded binders cannot be checked at their inferred static types.
#guard both fun t =>
  ["let (xyz,b) = ((let y = X in X),true)",
   "let (xyz,_) = (X,if true then true else (let y = X in false))",
   "type r = <|slot : t|> let <|slot=xyz|> = <|slot=(let y = X in X)|>"].all (fun e =>
    error? t (nominal ++ e) == some "cannot check restricted variable names in a pattern initializer") &&
  error? t (nominal ++ "let f = let [xyz] = [(let y = X in X)] in true") ==
    some "cannot check restricted variable names in this expression"

-- A bare Box binds a variable because the constructor takes an argument.
-- A bare X is a nullary constructor. A closed value y has no restriction.
#guard both fun t =>
  ["val f : t -> bool let f x = match x with Box -> true end",
   "val f : box -> bool let f b = match b with Box Box -> true end",
   "val f : t -> bool let f Box = true"].all fun e =>
    error? t (nominal ++ e) == some "variable name Box is restricted at Sample.t"

#guard both fun t =>
  ["val f : t -> bool let f X = true", "val f : bool -> bool let f Box = Box",
   "let (y : u) = X", "let y = (X : u) let z = match y with X -> true end"].all fun e =>
    (error? t (nominal ++ e)).isNone

-- Even an unused alias is checked here. Pinned Lem checks it only on use.
#guard both fun t =>
  error? t (nominal ++ "val f : t -> bool let f (_ as y) = true") ==
    some "variable name y is restricted at Sample.t" &&
  error? t (nominal ++ "val f : t * bool -> bool let f ((xyz,b) : bool * bool) = b") ==
    some "pattern annotation mismatch"

#guard both fun t =>
  let base := ("base.lem", nominal)
  let mid := ("mid.lem", "include import Base")
  let client := fun name => ("use.lem", "open import Mid val f : box -> bool let f = function Box (" ++
    name ++ " : u) -> true end")
  (Standard.linkSources t [base,mid,client "xyz"]).isOk &&
    match Standard.linkSources t [base,mid,client "y"] with
    | .ok _ => false
    | .error err => err.message == "variable name y is restricted at Base.t"

run_elab do
  for name in [``Datatype.Source.DeclaresAll.supportedSection, ``Standard.Linked.supportedSection,
      ``strip_feed, ``row_iff, ``compiled_iff, ``closed_binders, ``all_rows,
      ``Trace.locate, ``file_alternative, ``file_inactive, ``direct_binders,
      ``input_iff, ``CodeOK.pattern, ``PatternOK.binders, ``PatternOK.installed,
      ``class?_iff, ``CharClass.matches_iff, ``Rule.fromClass_iff, ``atom?_iff, ``rule?_iff,
      ``Sites.unique, ``Sites.map, ``Sites.collect, ``validate_iff, ``Safe.every, ``Safe.map, ``Safe.local, ``Safe.lambda,
      ``Safe.global_iff, ``Safe.typed_iff, ``Safe.letIn, ``CodeOK.obligation, ``CodeOK.claim, ``CodeOK.definition, ``local_entry,
      ``imported, ``registered, ``file_checked, ``Standard.Linked.client_checked] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.NameRestriction
