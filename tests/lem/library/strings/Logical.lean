module

import Lean.Data.Json
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Check complete String, String_extra and Show files with sliced imports -/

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
   ("set", [(1, 43), (113, 122), (183, 188), (513, 522)]), ("set_extra", [(1, 25), (83, 89)]),
   ("map", [(1, 18), (44, 50), (119, 123), (232, 243)]),
   ("show", []), ("string_extra", []),
   ("relation", [(1, 38), (73, 74), (228, 233), (281, 284), (420, 424), (620, 630), (689, 695)]),
   ("show_extra", [])]

private def read (dir : System.FilePath) : IO (List Surface.File) :=
  ranges.mapM fun (name, spans) => do
    let file := name ++ ".lem"
    let text ← IO.FS.readFile (dir / file)
    let f ← IO.ofExcept ((Surface.parseFileNamed file text).mapError toString)
    let select := fun (d : Surface.Decl) => spans.isEmpty ||
      spans.any (fun (lo, hi) => lo ≤ d.span.start.line && d.span.start.line ≤ hi)
    return { f with decls := f.decls.filter select }

-- Keep all four number instances. The second probe below uses the complete file.
private def numbersOnly (fs : List Surface.File) :=
  fs.map fun f => if moduleName f != some "Show_extra" then f else
    { f with decls := f.decls.filter fun d => d.span.start.line ≤ 20 }

private def display := "open import Num Show Show_extra
val natDisplay : nat -> string
let natDisplay x = show x
val naturalDisplay : natural -> string
let naturalDisplay x = show x
val signed : int -> string
let signed x = show x
val integerDisplay : integer -> string
let integerDisplay x = show x"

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

private def check (t : Surface.Target) (fs client collections : List Surface.File) :
    Check (Option Surface.Diagnostic) :=
  (link t (fs ++ client)).bind fun ⟨p, d⟩ => do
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
    for name in ["natDisplay", "naturalDisplay", "signed", "integerDisplay"] do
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

    -- Reuse the imports without adding specifications to the original aliases.
    -- Report failures inside Transform separately from incorrect imports.
    match link t (fs ++ collections) with
    | .error e =>
      if e.span.start.file == "transform.lem" then return some e else throw e
    | .ok ⟨_, linked⟩ =>
      unless linked.separated do reject default "overlapping collection registry"
      for name in ["legacy_at", "legacy_all", "legacy_exist", "legacy_choose", "legacy_elements", "legacy_size"] do
        unless (linked.world.lookup ["Collections_client", name]).isSome do
          reject default s!"missing collection client {name}"
      return none

-- Run all of Show_extra, including both unannotated formatters. Only diagnostics
-- in that file are expected. Keep the original Relation and Set declarations.
private def checkExtra (t : Surface.Target) (fs : List Surface.File) : Check (Option Surface.Diagnostic) :=
  match link t fs with
  | .error e => if e.span.start.file == "show_extra.lem" then .ok (some e) else .error e
  | .ok ⟨_, d⟩ =>
    if d.separated && (d.world.lookup ["Show_extra", "stringFromSet"]).isSome &&
        (d.world.lookup ["Show_extra", "stringFromRelation"]).isSome
    then .ok none else reject default "missing set or relation display or overlapping registry"

public def main (args : List String) : IO Unit := do
  let [dir, path] := args | throw (IO.userError "expected Lem library and migration input JSON")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let (ss, larger) : Sources × Sources ← IO.ofExcept (Lean.fromJson? json)
  let client ← IO.ofExcept ((parseSources ss).mapError toString)
  let collections ← IO.ofExcept ((parseSources larger).mapError toString)
  let probe ← IO.ofExcept ((Surface.parseFileNamed "display.lem" display).mapError toString)
  let fs ← read dir
  for t in [Surface.Target.hol, .isabelle] do
    let diag ← IO.ofExcept ((check t (numbersOnly fs) (client ++ [probe]) collections).mapError toString)
    IO.println s!"{repr t} elaborated 28 String and 14 String_extra assertions with Show and sliced imports"
    IO.println s!"{repr t} collection aliases {diag.map toString |>.getD "linked"}"
    let extra ← IO.ofExcept ((checkExtra t fs).mapError toString)
    IO.println s!"{repr t} complete Show_extra {extra.map toString |>.getD "linked"}"
