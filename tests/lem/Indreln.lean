module

import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Indreln.Source.Adapter.Schedule.Tests
import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Indreln.Source.Adapter.Schedule.Tests
meta import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Defs

/-! # Observe the same two inputs and the entire small Peano grid as OCaml -/

open Silmaril.Logic.Lem Indreln Indreln.Examples Indreln.Examples.Arithmetic

private def rows (t : Surface.Target) (text : String) : Elaboration.Check (Bool → List Bool) :=
  (Standard.linkSources t [("plain.lem", text)]).bind fun d => do
    let w := d.development.world
    let some ⟨s, c⟩ := w.lookup ["Plain", "rows"] | Elaboration.reject default "missing function"
    if h : s = ⟨0, .arr .bool (.list .bool)⟩ then return w.runtime ⟨0, .arr .bool (.list .bool)⟩ (h ▸ c) Fin.elim0
    else Elaboration.reject default "wrong function scheme"

private def first (t : Surface.Target) (text : String) : Elaboration.Check (Bool → Option Bool) :=
  (Standard.linkSources t [("optional.lem", text)]).bind fun d => do
    let w := d.development.world
    let some ⟨s, c⟩ := w.lookup ["Optional", "rows"] | Elaboration.reject default "missing option"
    let some r := d.prepared.results? | Elaboration.reject default "missing result carriers"
    let eq : w.types = d.prepared.types := d.development.files.extension.types_eq
    let R : Source.Adapter.Results w.types := eq.symm ▸ r
    let ty : Core.Scheme := ⟨0, .arr .bool (Source.Adapter.maybeTy .bool)⟩
    if h : s = ty then
      let f := w.runtime ty (h ▸ c) Fin.elim0
      return fun b => (R.maybeAt Fin.elim0 .bool).symm (f b)
    else Elaboration.reject default "wrong option scheme"

private def arithmeticShape (f : Surface.File) : Bool :=
  match (f.decls.map (·.val) : List Surface.DeclNode) with
  | [.modules .., .types [ty], .relations _ [a] as, .relations _ [m] ms] =>
    ty.name.val == "nat" && a.name.val == "add" && m.name.val == "mul" &&
    !Source.generates [a, m] && as.map (·.name.val) == ["add0","addN"] &&
    ms.map (·.name.val) == ["mul0","mulN"]
  | _ => false

private def diagnostic (t : Surface.Target) (sources : Elaboration.Sources) (expected : String) : IO Unit :=
  match Standard.linkSources t sources with
  | .ok _ => throw (IO.userError "unexpected link success, revisit the documented boundary")
  | .error e =>
    unless e.span.start.file == "indreln2.lem" && e.message.contains expected do
      throw (IO.userError (toString e))

public def main (args : List String) : IO Unit := do
  let dir :: libs := args | throw (IO.userError "expected work directory and library files")
  let source ← IO.FS.readFile (dir ++ "/indreln2.lem")
  unless (Surface.parseFileNamed "indreln2.lem" source).toOption.any arithmeticShape do
    throw (IO.userError "expected the two original predicate-only groups")
  let library ← libs.mapM fun (p : String) => do pure (p, ← IO.FS.readFile p)
  for t in [Surface.Target.hol, .isabelle] do
    diagnostic t (("indreln2.lem", source) :: library) "conflicting datatype publication"
    diagnostic t [("indreln2.lem", (source.replace "nat" "peano").replace "open import Pervasives_extra" "")]
      "cannot decide predicate argument equality"
  let join := Source.Adapter.Schedule.Tests.group.replace "; first : input -> output -> option" ""
  let mut plain := join
  for (w,c) in [("PW","pcheck"), ("CW","ccheck"), ("JW","jcheck")] do
    plain := (plain.replace (" witness type " ++ w ++ "; check " ++ c) "").replace ("list " ++ w) "list"
  let optional := plain.replace "output -> list" "output -> option"
  for (name, text) in [("join",join), ("plain",plain), ("optional",optional)] do
    IO.FS.writeFile (dir ++ "/" ++ name ++ ".lem") ("open import Pervasives_extra\n" ++ text)
  let .ok hol := rows .hol plain | throw (IO.userError "HOL scheduling failed")
  let .ok isa := rows .isabelle plain | throw (IO.userError "Isabelle scheduling failed")
  let .ok hopt := first .hol optional | throw (IO.userError "HOL option failed")
  let .ok iopt := first .isabelle optional | throw (IO.userError "Isabelle option failed")
  for b in [false, true] do
    unless hol b == isa b && hopt b == (hol b).head? && hopt b == iopt b do
      throw (IO.userError "the targets or choices disagree")
    IO.println s!"{b} {String.intercalate "," ((hol b).map toString)}"
  for a in [:10] do
    for b in [:10] do
      let (p,u) := addition a b
      let (q,v) := multiplication a b
      unless Generation.agrees eqs (Generation.check Peano.model eqs u) (triple a b p) &&
          Generation.agrees eqs (Generation.check runtime eqs v) (triple a b q) do
        throw (IO.userError "witness failed to check")
      IO.println s!"{a} {b} {p} {q}"
