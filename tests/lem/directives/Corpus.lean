module

public import Lean.Data.Json
public import Silmaril.Logic.Lem.Directives.Tests
meta import Silmaril.Logic.Lem.Directives.Tests
import Silmaril.Logic.Lem.Directives.Linker.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Tests
import Silmaril.Logic.Lem.Directives.Linker.Carriers.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Carriers.Tests
import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Tests
import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs
meta import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Shallow.Defs
meta import Silmaril.Logic.Lem.Shallow.Defs
import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs
import Silmaril.Logic.Lem.Directives.Linker.Output.Check
meta import Silmaril.Logic.Lem.Directives.Linker.Output.Check
import Silmaril.Logic.Lem.Recursion.Source.Hooks
meta import Silmaril.Logic.Lem.Recursion.Source.Hooks

/-! Replay directive processing against resolution snapshots from pinned Lem. -/

open Silmaril.Logic.Lem Surface Directives
open Elaboration (Key)
open Lean (FromJson ToJson)
deriving instance FromJson for Target, Component
deriving instance Hashable for Component, Subject, Target

structure Query where
  kind : Component
  src : Key
  key : Key
  arity : Nat
  deriving FromJson

structure Event where
  tag : String
  dst : List Target
  queries : List Query
  deriving FromJson

private def snapshot (es : List Event) : Resolver := fun kind src => do
  let q ← (es.flatMap (·.queries)).find? fun q => q.kind == kind && q.src == src
  return ⟨q.key, q.arity⟩

private def tag : Admin ⊕ Requirement → String
  | .inl (.rename _) => "rename"
  | .inl (.ascii ..) => "ascii"
  | .inl (.termination _) => "termination"
  | .inl (.message _) => "message"
  | .inr (.term t) => match t.origin with
    | .inline => "inline"
    | .transform => "transform"
    | .instanceMethod => "method"
    | .targetRep => "term"
  | .inr (.typeRep ..) => "type"
  | .inr (.sorts _) => "sorts"
  | .inr (.family _) => "family"
  | .inr (.backend ..) => "backend"

private def walk (key : Key) : Nat → List Decl → IO (List (Key × Decl))
  | 0, _ => throw <| IO.userError "module nesting too deep"
  | k+1, ds => do
    let mut rows := #[]
    for d in ds do
      rows := rows.push (key, d)
      if let .moduleDef n inner := d.val then
        rows := rows ++ (← walk (key ++ [n.val]) k inner).toArray
    return rows.toList

private def checked {α : Type} : Except Diagnostic α → IO α
  | .error e => throw <| IO.userError (toString e)
  | .ok x => return x

abbrev Slots := Std.HashMap (Target × Subject) Slot

-- The recursion policy supplies exactly List.(::) at the specification.
-- The following ASCII directive must export the same key to an importing file.
private def checkCons (t : Target) (block : String) : Elaboration.Check Bool :=
  let ss := [("list.lem", block), ("client.lem", "import List let one = List.cons true [false]")]
  let a := (Recursion.Source.adapter t .unit).combine (Directives.Linker.adapter t .unit) rfl
  (Elaboration.linkSourcesWith _ .unit a.hooks ss).map fun d =>
    let w := d.development.world
    let k := Recursion.Spine.Cons.key
    (d.development.exports.lookup "List").any (fun m => m.exports.values.lookup "cons" == some k) &&
    (w.lookup k).any (fun c => decide (c.1 = Recursion.Spine.Cons.scheme)) &&
    (w.lookup ["List", "cons"]).isNone && (w.lookup ["Client", "one"]).isSome

private def checkConst (file : File) (slots : Slots) : IO Unit := do
  let sym : Subject := ⟨.function, ["Function", "const"]⟩
  let some sig := file.decls.findSome? (fun d => match d.val with
    | .spec n _ sig => if n.val == "const" then some sig else none
    | _ => none) | throw <| IO.userError "missing const specification"
  let some i := (slots.getD (.isabelle, sym) {}).obligations.term
    | throw <| IO.userError "missing inline const"
  let some h := (slots.getD (.hol, sym) {}).obligations.term
    | throw <| IO.userError "missing HOL override"
  unless (← checked (Directives.Tests.testConst sig i)) && h.val.source?.isNone do
    throw <| IO.userError "const expansion or foreign override failed"

open Elaboration Directives.Linker in
private def checkDebug (t : Surface.Target) (src : String) : Check Bool :=
  let D := Library.Scalar.types Core.TypeModel.unit
  let combo := (adapter t D).combine (Library.Adapter.adapter t Core.TypeModel.unit) rfl
  let client := "open import Debug let inline keep a b = a
    assert p : keep true (print_endline \"ok\")
    assert q : keep false (print_string \"ok\")"
  (linkSourcesWith _ D combo.hooks [("probe.lem", client), ("debug.lem", src)]).map fun b => Id.run do
    let some file := b.development.exports.lookup "Debug" | return false
    let settings := presentation file.exports t ⟨.mod, ["Debug"]⟩
    let .ok h := Output.ofBuild b.development | return false
    let theory := if t == .hol then "lem_debugTheory" else "Lem_debug"
    return settings.renamed == some "Lem_debug" && Output.openName h.val t ["Debug"] == some theory &&
      b.development.claims.map (·.run) == [true, false] &&
      b.development.claims.all fun c => c.term.erase matches .bool _

private def replay (file : File) (ds : List (Key × Decl)) (rows : List (List Event)) : IO Nat := do
  if ds.length != rows.length then
    throw <| IO.userError s!"{file.filename} declaration counts {ds.length} vs {rows.length}"
  let mut slots : Slots := {}
  let mut installed := 0
  let defaults := Linker.Output.defaults [file]
  let mut settings : Std.HashMap Target Linker.Output.History := {}
  for (key, d) in ds, es in rows do
    let us ← checked (prepare (snapshot es) key d)
    let err := IO.userError s!"{file.filename}:{d.span.start.line} directive differs"
    unless us.length == es.length do throw err
    for u in us, e in es do
      let sym := match e.queries.head? with
        | none => Subject.mk .mod key
        | some q => Subject.mk q.kind q.key
      unless u.subject == sym && u.destinations == e.dst && tag u.effect == e.tag do throw err
      for t in u.destinations do
        let next ← checked (Slot.install t sym (slots.getD (t, sym) {}) u)
        slots := slots.insert (t, sym) next
        installed := installed + 1
        if let .inl op := u.effect then
          -- Val and method aliases come from the source scan, without
          -- consulting the reference keys. Only explicit rows go on top.
          let prev := settings.getD t defaults
          let h := if d.val matches .directive _ then (sym, op) :: prev else prev
          let out := Linker.Output.read h sym
          let expected := next.presentation
          unless out.renamed == expected.renamed && out.ascii == expected.ascii &&
              out.message == expected.message && out.automatic == expected.automatic do
            throw <| IO.userError s!"{file.filename}:{d.span.start.line} presentation differs for {repr t}"
          settings := settings.insert t h
  if file.filename == "examples/cpp/cmm.lem" then
    let block := String.intercalate "\n" (((file.source.splitOn "\n").drop 173).take 24)
    for target in [Target.hol, .ocaml] do
      unless ← checked (Directives.Linker.Carriers.Tests.checkCmm target block) do
        throw <| IO.userError s!"Cmm.lem lines 174–197 failed for {repr target}"
  if file.filename == "library/basic_classes.lem" then
    let lines := file.source.splitOn "\n"
    let block := String.intercalate "\n" ((lines.drop 85).take 16)
    unless ← checked (Directives.Linker.OrderingTokens.Tests.checkBlock block) do
      throw <| IO.userError "Basic_classes.lem lines 86–101 failed for HOL"
    let defaults := block ++ "\n" ++ String.intercalate "\n" ((lines.drop 165).take 31)
    for target in [Target.hol, .isabelle] do
      unless ← checked (Directives.Linker.OrderingTokens.Tests.checkDefaults target defaults) do
        throw <| IO.userError s!"Basic_classes.lem unavailable defaults failed for {repr target}"
  if file.filename == "library/bool.lem" then
    for target in [Target.hol, .isabelle] do
      unless ← checked (Directives.Linker.Tests.checkBool target file.source) do
        throw <| IO.userError s!"Bool.lem representations failed for {repr target}"
  if file.filename == "library/list.lem" then
    let block := String.intercalate "\n" (((file.source.splitOn "\n").drop 33).take 3)
    for target in [Target.hol, .isabelle] do
      unless ← checked (checkCons target block) do
        throw <| IO.userError s!"List.lem lines 34–36 failed for {repr target}"
  if file.filename == "library/debug.lem" then
    for target in [Target.hol, .isabelle] do
      unless ← checked (checkDebug target file.source) do
        throw <| IO.userError s!"Debug.lem failed through the linker for {repr target}"
  if file.filename == "library/function.lem" then
    checkConst file slots
    let block := String.intercalate "\n" ((file.source.splitOn "\n").drop 6)
    for target in [Target.hol, .isabelle] do
      unless ← checked (Directives.Linker.Tests.checkFunction target block) do
        throw <| IO.userError s!"Function.lem lines 7–78 failed through the linker for {repr target}"
  return installed

private def slice (s : String) (first last : Nat) : String :=
  String.intercalate "\n" (((s.splitOn "\n").drop (first - 1)).take (last + 1 - first))

-- Select all eight original overrides. Run the nat block separately with
-- the standard strict order and an equality predicate supplied by the test.
private def checkDefaults (t : Target) (basic : String) (num : Surface.File) :
    Elaboration.Check Bool := do
  let pairs := (num.decls.zip num.decls.tail).filterMap fun (d, e) => do
    let a ← Linker.Fallback.bare? d.val
    guard (Elaboration.components a.val.ref == ["defaultCompare"])
    let _ ← Linker.Fallback.following t a.val [d, e]
    return a.val.name.val
  unless pairs == ["nat", "natural", "int", "int32", "int64", "integer", "rational", "real"].map (· ++ "Compare")
    do return false
  let eqAlias := "let byOrder x y = if natLess x y then false else if natLess y x then false else true
    declare ascii_rep function byOrder = `natEq`"
  let cmp := String.intercalate "\n" ["open import Basic_classes", slice num.source 251 251,
    eqAlias, slice num.source 276 278]
  let bs := String.intercalate "\n" [slice basic 86 105, slice basic 166 204]
  let client := "open import Basic_classes Num
    val less : nat -> nat -> bool
    let less x y = orderingIsLess (natCompare x y)
    val equal : nat -> nat -> bool
    let equal x y = orderingIsEqual (natCompare x y)
    val greater : nat -> nat -> bool
    let greater x y = orderingIsGreater (natCompare x y)"
  let fs ← Elaboration.parseSources [("basic_classes.lem", bs)]
  let more ← Elaboration.parseSources [("use.lem", client), ("num.lem", cmp)]
  (Standard.prepare t fs).bind fun p =>
    let hooks := ((Linker.Fallback.adapter t p.types).combine p.adapter rfl).hooks
    (Elaboration.linkFilesWith _ p.types hooks fs).bind fun base =>
      (Elaboration.linkAfter hooks base more).map fun b =>
        let test (name : String) := do
          let g ← Shallow.value? b ["Use", name] ⟨0, .arr .nat (.arr .nat .bool)⟩
          let f : Nat → Nat → Bool := g.apply Fin.elim0
          return [f 2 1, f 2 2, f 2 3]
        b.world.vacant ["Basic_classes", "defaultCompare"] &&
          test "less" == some [false, false, true] && test "equal" == some [false, true, false] &&
          test "greater" == some [true, false, false]

private def inspect (directory : System.FilePath) (path : String)
    (rows : Option (List (List Event))) : IO Lean.Json := do
  let src ← IO.FS.readFile (directory / path)
  let .ok file := parseFileNamed path src | return .null
  if path == "library/num.lem" then
    let basic ← IO.FS.readFile (directory / "library/basic_classes.lem")
    for t in [Target.hol, .isabelle] do
      unless ← checked (checkDefaults t basic file) do
        throw <| IO.userError s!"Num.lem inline defaults failed for {repr t}"
  let some mod := (System.FilePath.mk path).fileStem | throw <| IO.userError "missing module"
  let ds ← walk [mod.capitalize] 32 file.decls
  let directives := ds.countP (fun (_, d) => d.val matches .directive _)
  if let some es := rows then
    return Lean.toJson (ds.length, directives, ← replay file ds es, 0)
  -- Without a typed snapshot, any required lookup must fail.
  let misses := ds.countP fun (key, d) => (prepare (fun _ _ => none) key d).toOption.isNone
  return Lean.toJson (ds.length, directives, 0, misses)

public def main (args : List String) : IO Unit := do
  let [dir, manifest] := args | throw <| IO.userError "expected directory and manifest"
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile manifest))
  let files : List (String × Option (List (List Event))) ← IO.ofExcept (Lean.fromJson? json)
  for (name, rows) in files do IO.println (← inspect dir name rows).compress
