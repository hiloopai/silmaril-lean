module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Indreln.Source.Mapped.Hints
import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Thms
import Silmaril.Logic.Lem.Standard.Thms
meta import Silmaril.Logic.Lem.Library.Lists.Mapping.Tests
meta import Lean.Util.CollectAxioms

/-! # A witness group with a repeated mapped call and an importing claim -/

namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Tests
open Elaboration Reconstruction
open scoped Shallow
set_option maxRecDepth 65536

-- Reuse the reduced map library and supply the conditional form of all.
-- These imports are AST fixtures. The two clients use certified parsing.
local macro "fixture%" : term => do
  let nums := Lem.Library.Lists.Mapping.Tests.numbers
  let list := "open import Num\n" ++ Lem.Library.Lists.Mapping.Tests.source ++ "
val all : forall 'a. ('a -> bool) -> list 'a -> bool
let all p xs = foldl (fun r e -> if p e then r else false) true xs"
  `([lem_ast% "num.lem" $(Lean.quote nums), lem_ast% "list.lem" $(Lean.quote list)])

private def imports : List Surface.File := fixture%
private def client := lem_files% ["probe.lem" => "
import List
indreln [R : bool -> bool witness type W; check verify;]
seed : forall. true ==> R true
and
rows : forall. List.all (fun b -> b) (List.map (fun x -> R x) [true;true]) ==> R false",
  "use.lem" => "import Probe assert rows : Probe.R false"]

private def level : String → Nat := fun _ => 0
private def joint {t} (p : Standard.Prepared t) := (policy t level).union p.rules rfl

private def jobs : List Job → Option Nat
  | [.install s d _, .claim key ..] =>
    if s.path == ["Probe"] && key == ["Use", "rows"] then some (Whole.operands d.val).length else none
  | _ => none

private def Matched (t : Surface.Target) : Prop :=
  ∃ (p : Standard.Prepared t) (lib : DevelopmentWith (joint p) p.types imports)
    (b : Build t lib.exports lib.world client.val) (x : Whole.BatchTree (profile t level) t client.val (eraseBuild b)),
    jobs b.files.jobs = some 4 ∧ x.Matches (alignment t level)

private noncomputable def matched? (t : Surface.Target) : Option (PLift (Matched t)) := do
  let some p := (Standard.prepare t (imports ++ client.val) (some Standard.fullPredicates)).toOption | none
  let some results := p.results? | none
  let supply : Supply p.types := ⟨Standard.fullPredicates _, p.layouts, p.witnessFields, p.witnesses, results⟩
  let telescope : Surface.Ty := ⟨default, .app ⟨⟨default, "bool"⟩, []⟩ []⟩
  let hooks := (extend level supply (fun _ _ => true) (fun _ => some telescope) p.adapter).hooks
  let some lib := (linkFilesWith _ _ hooks imports).toOption | none
  let some b := (buildWith t lib.exports lib.world (Hooks.forward (w := World.start _ _) hooks lib.files.extension)
    client.val.length client.val).toOption | none
  let ⟨ok⟩ ← (reader p.ownsRelations level).files? b.files lib.files.extension.rules_eq
  if h : jobs b.files.jobs = some 4 then
    return ⟨(Whole.build_ready_iff b).mp ok |>.elim fun x hx => ⟨p, lib, b, x, h, hx⟩⟩
  else none

private theorem both (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) : Matched t :=
  ((matched? t).get (by rcases ht with rfl | rfl <;> lem_rfl)).down

run_elab do
  for n in [``both, ``aligned_iff, ``covered_iff, ``Site.tree_at, ``Site.populated, ``Site.reduct,
      ``Site.accepts_iff, ``Site.unfolds,
      ``nested_matches, ``combined, ``source_nested, ``operands_eq] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Tests
