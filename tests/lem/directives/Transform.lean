module

import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Aliases
import Silmaril.Logic.Lem.Directives.Refactoring.Meaning
import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs
import tests.lem.standard.Logical
import tests.lem.library.words.Logical
meta import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Check
meta import Silmaril.Logic.Lem.Directives.Refactoring.Meaning
meta import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
meta import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs
meta import tests.lem.standard.Logical
meta import tests.lem.library.words.Logical

/-! # Transform and clients actually emitted by the pinned Lem compiler -/

open Silmaril.Logic.Lem Core Elaboration Directives.Refactoring
open Library.Lists.Unfoldr (Outside Supply table adapterWith)

-- Store the mathematical interpretation without executing it. In
-- particular no claim or off-domain function is evaluated by the driver.
private def outside : Outside := fun _ _ _ _ => []
@[extern "lem_test_no_unfoldr_evaluator"]
private def completeAt (prior : List TypeCtor) (D : TypeModel) (δ : TyEnv 2)
    (f : Recursion.Unfold.State δ → @Val 2 D δ Recursion.Unfold.output) (x : Recursion.Unfold.State δ) :=
  table outside prior D δ f x
private def supplied : Supply outside := ⟨completeAt, rfl⟩

private def client {w t reg xs ys} (x : Build t reg w xs) (y : Build t reg w ys)
    (k : Key) : Check Unit := do
  let some ⟨s, _⟩ := x.world.lookup k | reject default s!"missing {repr k}"
  let some u := Shallow.value? x k s | reject default s!"inaccessible {repr k}"
  let some v := Shallow.value? y k s | reject default s!"changed scheme for {repr k}"
  unless u.key == k && v.key == k do reject default s!"shadowed {repr k}"
  let some eq := compare? (Γ := Fin.elim0) x.files.extension y.files.extension
    (Indreln.Binders.global (n := s.arity) u.symbol) (Indreln.Binders.global v.symbol)
    | reject default s!"cannot compare emitted {repr k}"
  have _ : u.apply = v.apply := eq.down.symbols
  return ()

private def clients {r D fs gs} (h : Hooks (some r) D) (d : DevelopmentWith r D fs)
    (c : Build r.target d.exports d.world gs) (src dst : List Surface.File) : Check Unit :=
  (Imports.suffix h (d.append c) src).bind fun x =>
    (Imports.suffix h d dst).bind fun y => do
      let a := x.val.files.jobs.flatMap CrossTarget.published
      let b := y.val.files.jobs.flatMap CrossTarget.published
      unless a.length == 13 && a.Nodup && a.Perm b do reject default "changed client keys"
      for k in a do client (c.append x.val) y.val k

private def exercise {r D} (h : Hooks (some r) D) (fs : List Surface.File)
    (old new : Surface.File) (src dst : List Surface.File) : Check String :=
  (linkFilesWith r D h fs).bind fun d => do
    let .error e := linkAfter h d [old] | reject default "unexpected success on the pinned Transform"
    unless e.span.start.line == 213 && e.message == "unbound value \"find_non_pure\"" do throw e
    return ← (Imports.suffix h d [new]).bind fun c => do
      let proof ← Imports.Transform.check c.val
      have hr : d.world.rules.isSome := by rw [d.files.extension.rules_eq]; rfl
      let some ap := Library.Lists.Inline.Check.binary? d.world.symbolEq hr .append
        | reject default "cannot verify imported append"
      let some rev := Library.Lists.Inline.Check.binary? d.world.symbolEq hr .reverse
        | reject default "cannot verify imported reverseAppend"
      have _ := proof.down.binary (k := ["Transform", "@"]) (by decide +kernel) ap
      have _ := proof.down.binary (k := ["Transform", "List", "append"]) (by decide +kernel) ap
      have _ := proof.down.binary (k := ["Transform", "List", "rev_append"]) (by decide +kernel) rev
      clients h d c.val src dst
      return s!"{d.order.length} imports, {d.files.jobs.length} jobs. {toString e}. " ++
        s!"Repair: {c.val.files.jobs.length} jobs, 47 equations, 8 type-only names. 13 client equations."

private def go (fs : List Surface.File) (old new : Surface.File) (src dst : List Surface.File)
    (isa : Bool) : Check String :=
  let prepare := fun t => Standard.prepare t (fs ++ [old]) (profile :=
    { Tests.Standard.mathematical t with words? := some Tests.Words.release })
  if isa then (prepare .isabelle).bind fun p =>
    exercise ((adapterWith supplied .isabelle p.groups).combine p.adapter rfl).hooks fs old new src dst
  else (prepare .hol).bind fun p =>
    let base := Library.Collections.Ordered.adapter p (fun _ _ _ => [])
    exercise ((adapterWith supplied .hol p.groups).combine base rfl).hooks fs old new src dst

private def read (dir : System.FilePath) (name : String) : IO Surface.File := do
  let raw ← IO.FS.readFile (dir / name)
  IO.ofExcept ((Surface.parseFileNamed name raw).mapError toString)

-- Quick regression with the original nodes and offsets. An empty range
-- list means the complete file. Absent modules contribute no declarations.
private def ranges : List (String × List (Nat × Nat)) :=
  [("bool", []), ("basic_classes", []), ("maybe", []), ("function", []), ("tuple", []),
   ("num", [(1, 95), (123, 123), (137, 137), (150, 150), (233, 363), (418, 561)]),
   ("list", [(1, 41), (62, 76), (183, 196), (228, 255), (261, 307), (317, 328), (339, 369), (395, 423),
      (468, 478), (816, 824), (837, 848), (859, 867), (876, 886), (959, 967), (978, 987)]),
   ("assert_extra", []), ("list_extra", [(1, 30), (39, 46), (97, 99), (111, 118), (133, 139)]),
   ("set_helpers", []), ("sorting", [(1, 15), (106, 121), (141, 162)]),
   ("set", [(1, 43), (51, 54), (65, 75), (86, 103), (113, 122), (150, 154), (183, 188),
     (315, 342), (390, 417), (513, 522), (596, 604), (616, 626), (657, 661)]),
   ("set_extra", [(1, 25), (83, 89), (146, 152)]),
   ("map", [(1, 18), (44, 50), (71, 77), (119, 123), (163, 170), (181, 186), (214, 216), (232, 243), (259, 269)]),
   ("map_extra", [(1, 22)]), ("pervasives", []), ("pervasives_extra", [])]

private def focus (f : Surface.File) : Surface.File :=
  match ranges.lookup ((f.filename.dropEnd 4).toString) with
  | some [] => f
  | none => { f with decls := [] }
  | some spans =>
    let inside := fun (d : Surface.Decl) => spans.any fun (lo, hi) => lo ≤ d.span.start.line && d.span.start.line ≤ hi
    { f with decls := f.decls.filter inside }

public def main (args : List String) : IO Unit := do
  let mode :: dir :: work :: target :: paths := args | throw (IO.userError "expected library, work, selection and imports")
  unless paths.length == 28 && (target == "isa" || target == "hol") do
    throw (IO.userError "expected 28 imports and isa or hol")
  let fs ← paths.mapM (read dir)
  let fs ← match mode with
    | "focused" => pure (fs.map focus)
    | "full" => pure fs
    | _ => throw (IO.userError "expected full or focused")
  let old ← read dir "transform.lem"
  let new ← read work "transform.lem"
  let names := ["migration_client.lem", "collections_client.lem"]
  let src ← names.mapM (read work)
  let emitted ← IO.FS.readFile (System.FilePath.mk work / "migration_client-processed.lem")
  let .error e := Surface.parseFileNamed "migration_client.lem" emitted
    | throw (IO.userError "unexpected success parsing (List.++)")
  unless e.span.start.line == 11 && e.message.contains "++" do throw (IO.userError (toString e))
  let dst ← names.mapM (read (System.FilePath.mk work / "out"))
  IO.println (mode ++ " " ++ target ++ " " ++ (← IO.ofExcept ((go fs old new src dst (target == "isa")).mapError toString)))
