module

import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.CrossTarget.Patterns.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Lean.Util.CollectAxioms

/-! # Paired source checks of simultaneous patterns -/

namespace Silmaril.Logic.Lem.CrossTarget.Patterns.Tests
open Elaboration
open scoped Shallow
set_option maxRecDepth 8192

-- The unparenthesized constructor has exactly the syntax of a new
-- function. Count both of its binders and no new declaration of Wrap.
private def parsed := lem_files% [
  "base.lem" => "type box = Wrap of bool * bool
    let ((left,right) as whole) : bool * bool = (true,false)",
  "use.lem" => "open import Base
    let Wrap first second = Wrap right left
    let _ = (first,second)
    let answer = second"]
private def h := lem_standard% parsed .hol
private def i := lem_standard% parsed .isabelle

private theorem accepted : (Spine.checkStrict (.standard h) (.standard i)).isOk := by lem_rfl
example : (compare h i true).isOk := by lem_rfl
example : (rows h i).map Site.key =
    [["Base","whole"],["Base","right"],["Base","left"],["Use","second"],["Use","first"],["Use","answer"]] := by lem_rfl
example : (Spine.standard h).patterns.map Prod.snd = [["whole","right","left"],["second","first"],[]] := by lem_rfl

private def groups (swap : Bool) : Sources :=
  [("source.lem", "let (flat,nest) = ((true,false,true),(false,(true,false)))"),
   ("client.lem", "open import Source
     val a : bool * bool * bool
     val b : bool * (bool * bool)
     let (a,b) = " ++ if swap then "(nest,flat)" else "(flat,nest)")]

private def record : Sources := [("fields.lem", "
type row = <| flag : bool; other : bool |>
declare ascii_rep field flag = `alias`
declare hol target_rep field alias r = r.other
declare isabelle target_rep field alias r = r.other
let <|flag=x; other=y|> = <|flag=true;other=false|>
assert result : if y then false else x")]

/-- Original inputs for the stock source checker. Warnings about
partial matches are distinct from rejection by the total-pattern rule. -/
public def cases : List (List (String × String) × Bool × Bool) :=
  [(parsed.val.map fun f => (f.filename, f.source), true, true),
   (record, true, true), (groups false, true, true), (groups true, false, false),
   ([("sample.lem","let (x,x) = (false,true)")], false, false),
   ([("sample.lem","let (x,y) = (false,x)")], false, false),
   ([("sample.lem","let _ = missing")], false, false),
   ([("sample.lem","type two = Empty | Full of bool let (Full x) = Full true")], true, false)]

private def check (ss : Sources) (expected : Bool) : Bool :=
  match Standard.linkSources .hol ss, Standard.linkSources .isabelle ss with
  | .ok u, .ok v => expected && (compare u v true).isOk && (Spine.checkStrict (.standard u) (.standard v)).isOk
  | .error _, .error _ => !expected
  | _, _ => false

#guard cases.all fun (ss, _, expected) => check ss expected
#guard (linkSources record true).toOption.any fun d =>
  observations d.hol == [(["Fields","result"],true)] && observations d.isa == observations d.hol

-- An otherwise well-typed extra name, wrong order or redirected key
-- is not the canonical simultaneous publication.
#guard (jobs h).any fun
  | .install s d p =>
    p.values == ["second","first"] &&
    !owns [] (.install s d {p with values := p.values.reverse}) &&
    !owns [] (.install s d {p with values := "Wrap" :: p.values}) &&
    !owns [(s.key "first", s.key "second")] (.install s d p)
  | _ => false

run_elab do
  for name in [``accepted, ``Spine.SelectionChecks.destructured, ``Spine.Named.row] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.CrossTarget.Patterns.Tests
