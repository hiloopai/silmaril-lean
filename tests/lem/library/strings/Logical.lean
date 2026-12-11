module

import Lean.Data.Json
import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
meta import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Check the four complete string and display files with selected imports -/

open Silmaril.Logic.Lem Elaboration

-- Use the certified mathematical profile from the Standard replay. Never run an
-- assertion or attempt to evaluate the polymorphic predicate quantifier.
private def link (t : Surface.Target) (fs : List Surface.File) :=
  Standard.linkFiles t fs (profile := Tests.Standard.mathematical t)

private theorem link_eq (t : Surface.Target) (fs : List Surface.File) :
    link t fs = Standard.linkFiles t fs (profile := Standard.mathematical t) := by
  rw [link, Tests.Standard.mathematical_eq]

-- Parse complete files first. Retain each selected node, including
-- both byte offsets, exactly as it occurred in the original input.
private def ranges : List (String × List (Nat × Nat)) :=
  [("bool", []), ("basic_classes", []), ("maybe", []), ("function", []), ("tuple", []),
   ("num", [(1, 95), (123, 123), (137, 137), (150, 150), (233, 363), (418, 561),
            (587, 655), (1154, 1229), (2137, 2143), (2180, 2185), (2191, 2195)]),
   ("list", [(1, 41), (183, 196), (316, 328), (339, 349), (468, 478), (593, 602)]), ("assert_extra", []),
   ("list_extra", [(1, 30), (39, 46), (97, 99), (111, 125)]),
   ("string", []),
   ("set_helpers", [(1, 18)]), ("sorting", [(1, 15)]),
   ("set", [(1, 43), (113, 122), (183, 188), (315, 322), (390, 413), (513, 522)]),
   ("set_extra", [(1, 25), (83, 89), (146, 152)]),
   ("map", [(1, 18), (44, 50), (119, 123), (232, 243)]),
   ("show", []), ("string_extra", []),
   ("relation", [(1, 38), (73, 74), (228, 233), (281, 284), (420, 424), (620, 630), (689, 695)]),
   ("show_extra", [])]

private def read (dir : System.FilePath) (fullList := false) : IO (List Surface.File) :=
  let imports := if fullList then ranges ++ [("map_extra", [(1, 24)])] else ranges
  imports.mapM fun (name, spans) => do
    let file := name ++ ".lem"
    let text ← IO.FS.readFile (dir / file)
    let f ← IO.ofExcept ((Surface.parseFileNamed file text).mapError toString)
    -- Complete imports of String, String_extra and Show.
    let spans := if fullList then match name with
      | "list" | "list_extra" | "num" | "sorting" => []
      | "set_helpers" => spans ++ [(34, 40)]
      | "set" => spans ++ [(48, 75), (86, 92), (97, 103), (150, 154), (332, 337),
                            (596, 604), (616, 627), (657, 661)]
      | "map" => spans ++ [(71, 78), (163, 170), (181, 184), (214, 216), (259, 269)]
      | _ => spans
    else spans
    let select := fun (d : Surface.Decl) => spans.isEmpty ||
      spans.any (fun (lo, hi) => lo ≤ d.span.start.line && d.span.start.line ≤ hi)
    return { f with decls := f.decls.filter select }

private def display := "open import Num Show Show_extra
val natDisplay : nat -> string
let natDisplay x = show x
val naturalDisplay : natural -> string
let naturalDisplay x = show x
val signed : int -> string
let signed x = show x
val integerDisplay : integer -> string
let integerDisplay x = show x
val boolSet : set bool -> string
let boolSet xs = show xs
val boolRelation : set (bool * bool) -> string
let boolRelation rel = stringFromRelation show rel"

-- The HOL4 dictionaries have executable magnitude and sign operations.
-- Test them with the complete Ord instances, including their compare fields.
open Core Library in
private def numeric {t r fs} (p : Standard.Prepared t) (d : DevelopmentWith r p.types fs) : Check Unit := do
  let rt := d.world.runtimeAt (d.files.extension.types_eq.trans p.scalars.eq_types.symm)
  let read (name : String) (a : Ty 0) : Check (@Val 0 (Scalar.types p.types) Fin.elim0 (.arr a Scalar.string)) :=
    (d.exported ⟨⟨default, "Display"⟩, [⟨default, name⟩]⟩ (.arr a Scalar.string)).map
      (fun u => @Term.value _ (Scalar.types p.types) _ _ rt u.term Fin.elim0)
  let natDisplay : Nat → List UInt8 ← read "natDisplay" .nat
  let natural : Nat → List UInt8 ← read "naturalDisplay" Scalar.natural
  let signed : Int → List UInt8 ← read "signed" Scalar.int
  let integer : Int → List UInt8 ← read "integerDisplay" Scalar.integer
  for n in [0, 1, 10021, 10^40 + 9] do
    let bytes := (toString n).toUTF8.data.toList
    unless natDisplay n == bytes && natural n == bytes do reject default s!"unsigned display at {n}"
    for i in [Int.ofNat n, -Int.ofNat n] do
      let digits := (toString i).toUTF8.data.toList
      unless signed i == digits && integer i == digits do reject default s!"signed display at {i}"

-- Both original definitions lack a val. Check the two computed signatures
-- before and after inserting dictionaries. In particular both ends of a
-- relation have the same type, and the formatter takes the entire edge.
open Core Library Library.Collections in
private def formatters {t r fs} (p : Standard.Prepared t) (part : Component p.rules r p.types)
    (d : DevelopmentWith r p.types fs) : Check Unit := do
  let a := Ty.param (0 : Fin 1)
  let shape (x : Ty 1) : Scheme := ⟨1, .arr (.arr x Scalar.string) (.arr (set x) Scalar.string)⟩
  let elem : Classes.Qualified := ⟨shape a, Op.toList.profile.needs⟩
  -- Lem infers Eq before SetType here. The explicit closure signature has the opposite order.
  let edge : Classes.Qualified := ⟨shape (.prod a a), Op.closure.profile.needs.reverse⟩
  let notes := (p.classes.trans part).readNotes (w := d.world) d.files.extension.rules_eq
  for (name, q) in [("stringFromSet", elem), ("stringFromRelation", edge)] do
    let key := ["Show_extra", name]
    let recorded := notes.any fun
      | .definition k sig => k == key && decide (sig = q)
      | _ => false
    unless recorded && decide ((d.world.lookup key).map Sigma.fst = some q.lower) do
      reject default s!"incorrect inferred or lowered signature for {key}"

private def checked {t r fs} (p : Standard.Prepared t) (part : Component p.rules r p.types)
    (d : DevelopmentWith r p.types fs) (fullList : Bool) : Check Unit := do
  unless d.separated do reject default "overlapping registry"
  for (owner, count) in [("String", 28), ("String_extra", 14)] do
    let some f := fs.find? (fun f => moduleName f == some owner) | reject default s!"missing {owner}"
    let labels := f.decls.filterMap fun decl => match decl.val with
      | .claim .assertion ts name e =>
        if selected t ts then some ([owner, name.val], e.span.start.offset, e.span.stop.offset) else none
      | _ => none
    let claims := d.claims.filter (fun c => c.key.head? == some owner)
    let actual := claims.map fun c => (c.key, c.source.span.start.offset, c.source.span.stop.offset)
    unless actual == labels && actual.length == count do
      reject default s!"missing, added or changed {owner} assertions"
  -- Both helpers are live. The two unsigned wrappers switch from
  -- external values on HOL4 to live definitions on Isabelle.
  for name in ["stringFromNatHelper", "stringFromNaturalHelper", "stringFromNat", "stringFromNatural",
               "stringFromInt", "stringFromInteger"] do
    let key := ["String_extra", name]
    let external := t == .hol && ["stringFromNat", "stringFromNatural"].contains name
    unless (d.world.lookup key).isSome && (p.numbers.lookup key).isSome == external do
      reject default s!"unexpected numeric binding {key}"
  formatters p part d
  for name in ["natDisplay", "naturalDisplay", "signed", "integerDisplay", "boolSet", "boolRelation"] do
    unless (d.world.lookup ["Display", name]).isSome do reject default s!"missing display {name}"
  -- The ordinary Isabelle wrapper still uses full equality at runtime.
  if t == .hol then numeric p d
  for key in [["String", "makeString"], ["String_extra", "nth"], ["String_extra", "stringLess"],
              ["Show", "stringFromMaybe"], ["Show", "stringFromPair"], ["Show", "stringFromListAux"],
              ["Show", "stringFromList"], ["Transform", "List", "fold_right"],
              ["Migration_client", "legacy_project"], ["Set", "size"], ["Set_extra", "choose"],
              ["Set_extra", "toList"], ["Map", "lookup"], ["Map", "all"], ["Map", "any"],
              ["Relation", "isTransitive"], ["Relation", "transitiveClosure"],
              ["Relation", "withoutTransitiveEdges"]] do
    unless (d.world.lookup key).isSome do reject default s!"missing value {key}"

  -- No type specifications are added to the original aliases. Require all
  -- seven checked exports of the same client used by both native provers.
  for name in ["legacy_at", "legacy_all", "legacy_exist", "legacy_choose", "legacy_elements", "legacy_size", "legacy_lfp"] do
    unless (d.world.lookup ["Collections_client", name]).isSome do
      reject default s!"missing collection client {name}"

  if fullList then
    let aliases := [
      ("Set", ["add", "for_all", "exist", "cardinal", "from_list", "is_empty", "image",
               "set_sigma", "equal", "finite", "fold", "choose", "to_list", "lfp"]),
      ("Pmap", ["add", "mem", "find", "for_all", "exist", "remove", "bindings"]),
      ("List", ["hd", "tl", "rev", "rev_append", "flatten", "rev_map", "fold_left", "fold_right",
                "for_all", "exist", "mem", "find_all", "assoc", "split", "combine", "sort",
                "stable_sort", "fast_sort", "length", "nth", "append"])]
    for (owner, names) in aliases do
      for name in names do
        unless (d.world.lookup ["Transform", owner, name]).isSome do
          reject default s!"missing migration alias {owner}.{name}"
    if (d.world.lookup ["Transform", "List", "find"]).isSome then
      reject default "unexpected implementation of Transform.List.find"

-- Like the mathematical Standard supplies, the table can be stored
-- during linking. There is deliberately no evaluator for a seed.
open Core Library.Lists in
@[extern "lem_test_no_unfoldr_evaluator"]
private def atSeed (old : List TypeCtor) (D : TypeModel) (δ : TyEnv 2)
    (f : Recursion.Unfold.State δ → @Val 2 D δ Recursion.Unfold.output)
    (x : Recursion.Unfold.State δ) : List (Recursion.Unfold.Item δ) :=
  Unfoldr.table (fun _ _ _ _ => []) old D δ f x

open Library.Lists in
private def check (t : Surface.Target) (fs : List Surface.File) (fullList : Bool) : Check Unit :=
  if fullList then
    (Standard.prepare t fs (profile := Tests.Standard.mathematical t)).bind fun p =>
      let supply : Unfoldr.Supply (fun _ _ _ _ => []) := ⟨atSeed, rfl⟩
      let a := (Unfoldr.adapterWith supply t p.groups).combine p.adapter rfl
      (linkFilesWith _ p.types a.hooks fs).bind fun d => do
        unless (d.world.lookup Unfoldr.key).isSome do reject default "missing guarded unfoldr"
        checked p (Component.right (a := Unfoldr.rules t) (b := p.rules) rfl) d true
  else (link t fs).bind fun ⟨p, d⟩ => checked p (.refl _) d false

public def main (args : List String) : IO Unit := do
  let fullList := args.head? == some "--full-list"
  let [dir, path] := (if fullList then args.drop 1 else args) |
    throw (IO.userError "expected Lem library and migration input JSON")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let ss : Sources ← IO.ofExcept (Lean.fromJson? json)
  let client ← IO.ofExcept ((parseSources ss).mapError toString)
  let probe ← IO.ofExcept ((Surface.parseFileNamed "display.lem" display).mapError toString)
  let fs ← read dir fullList
  let runs := [Surface.Target.hol, .isabelle].map fun t =>
    (t, Task.spawn fun _ => check t (fs ++ client ++ [probe]) fullList)
  for (t, run) in runs do
    IO.ofExcept (run.get.mapError toString)
    let scope := if fullList then "complete imports with guarded unfoldr" else "sliced imports"
    IO.println s!"{repr t} elaborated 28 String and 14 String_extra assertions with Show and {scope}"
    IO.println s!"{repr t} linked complete Show_extra, both formatter signatures and the collection migration client"
    if fullList then IO.println s!"{repr t} linked 14 Set, 7 Pmap and 21 List aliases in Transform without List.find"
