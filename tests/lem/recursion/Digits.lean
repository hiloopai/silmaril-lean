module

import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # The two pinned decimal loops with the actual Num and Eq dictionaries -/

open Silmaril.Logic.Lem Core Elaboration Library

private def keep (file : String) (i : Nat) : Bool :=
  match file with
  | "num" => i ≤ 561 || i == 2180
  | "list" => 34 ≤ i && i ≤ 41
  | "string_extra" => i ≤ 7 || i == 28 || (40 ≤ i && i ≤ 47) || (60 ≤ i && i ≤ 67)
  | _ => true

private abbrev Helper := Nat → List UInt8 → List UInt8
private def sites := [(41, "stringFromNatHelper"), (61, "stringFromNaturalHelper")]

private def helpers (t : Surface.Target) (fs : List Surface.File) : Check (Helper × Helper) :=
  (Standard.linkFiles t fs (some Tests.Numbers.predicates) (some (Tests.Numbers.reals t))).bind fun ⟨p, d⟩ => do
    let jobs := d.files.jobs.filterMap fun job => match job with
      | .install s ⟨span, .value (.recursive _ [_])⟩ pub =>
        if s.path == ["String_extra"] then some (span.start.line, pub) else none
      | _ => none
    unless jobs == sites.map (fun (line, name) => (line, {values := [name]})) do
      reject default "unexpected recursive helper installations"
    for (_, name) in sites do
      unless (p.numbers.lookup ["String_extra", name]).isNone do
        reject default s!"unexpected primitive {name}"
    let h := d.files.extension.types_eq.trans p.scalars.eq_types.symm
    let bytes := Ty.list (Scalar.char : Ty 0)
    let read (name : String) (a : Ty 0) : Check (@Val 0 (Scalar.types p.types) Fin.elim0 (.arr a (.arr bytes bytes))) :=
      (d.exported ⟨⟨default, "String_extra"⟩, [⟨default, name⟩]⟩ (.arr a (.arr bytes bytes))).map
        (fun u => @Term.value _ (Scalar.types p.types) _ _ (d.world.runtimeAt h) u.term Fin.elim0)
    let f : Helper ← read "stringFromNatHelper" .nat
    let g : Helper ← read "stringFromNaturalHelper" Scalar.natural
    return (f, g)

private def load (dir name : String) (edit : String → String := id) : IO Surface.File := do
  let file := name ++ ".lem"
  let text ← IO.FS.readFile (System.FilePath.mk dir / file)
  let f ← IO.ofExcept ((Surface.parseFileNamed file (edit text)).mapError toString)
  return {f with decls := f.decls.filter fun d => keep name d.span.start.line}

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a pinned Lem library directory")
  let imports ← ["bool", "basic_classes", "num", "list"].mapM fun name => load dir name
  let good ← load dir "string_extra"
  let offset ← load dir "string_extra" (·.replace "n mod 10 + 48" "n mod 10 + 49")
  for t in [Surface.Target.hol, .isabelle] do
    let (f, g) ← IO.ofExcept ((helpers t (imports ++ [good])).mapError toString)
    for n in [0, 1, 9, 10, 42, 10021, 10^60+1] do
      for acc in [[], [0, 255]] do
        let expected := if n = 0 then acc else (toString n).toUTF8.data.toList ++ acc
        unless f n acc == expected && g n acc == expected do
          throw (IO.userError s!"wrong digits at {n}")
    let (f', g') ← IO.ofExcept ((helpers t (imports ++ [offset])).mapError toString)
    unless f' 10 [255] == [50, 49, 255] && g' 10 [0] == [50, 49, 0] do
      throw (IO.userError "lost the changed accumulator update")
    for (line, name) in sites do
      let body := s!"let rec {name} n acc =\n  if n = "
      let bad ← load dir "string_extra" (·.replace (body ++ "0 then") (body ++ "1 then"))
      match helpers t (imports ++ [bad]) with
      | .ok _ => throw (IO.userError s!"accepted a nonzero stopping constant in {name}")
      | .error err =>
        unless err.span.start.line == line + 1 && err.message.contains "cannot certify decreasing division" do
          throw (IO.userError s!"unexpected rejection {err}")
    IO.println s!"{repr t} checked both helpers on 14 input and suffix pairs, changed updates and rejected guards"
