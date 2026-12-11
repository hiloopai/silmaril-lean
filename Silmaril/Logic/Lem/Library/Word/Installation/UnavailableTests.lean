module

import all Silmaril.Logic.Lem.Library.Word.Installation.Unavailable
meta import Silmaril.Logic.Lem.Library.Word.Installation.Unavailable
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Type-only word injection with a qualified OCaml printer -/

namespace Silmaril.Logic.Lem.Library.Word.Installation.Unavailable.Tests
open Core Elaboration CrossTarget.Scheduled
open scoped Shallow
set_option maxRecDepth 60000

private def files := lem_files% [
  "num.lem" => "type natural",
  "machine_word.lem" => "open import Num type mword 'a type ty8
val ocaml_inject : forall 'a. nat * natural -> mword 'a
declare ocaml target_rep function ocaml_inject = `Lem.machine_word_inject`",
  "client.lem" => "open import Machine_word"]

private def alternatives := lem_files% ["machine_word.lem" => "
val ocaml_inject : forall 'a. natural * nat -> mword 'a
declare ocaml target_rep function ocaml_inject = `Other.machine_word_inject`
let ocaml_inject x = x"]

private def probe (t : Surface.Target) : Bool :=
  match Standard.linkFiles t files.val with
  | .error _ => false
  | .ok ⟨plan, b⟩ =>
    b.separated && b.world.vacant key &&
    ((publicNames b.exports).unavailableAt key).any (·.scheme == ocamlInjection) &&
    (sites b.files).any fun z =>
      let hr := z.through.rules_eq.symm.trans b.files.extension.rules_eq
      let hd := z.through.types_eq.symm.trans b.files.extension.types_eq
      (reader plan (Component.refl _) hr hd z.install).isSome && Id.run do
        let [other] := alternatives.val | return false
        let [wrongType, wrongToken, rival] := other.decls | return false
        let s := z.scope
        let hidden := plan.classes.note hr (.definition SizeOp.zeroExtend.key SizeOp.zeroExtend.qualified)
        let check := check? plan hd z.install.extension
        return (check s wrongType z.pub).isNone &&
          (check {s with remaining := [z.decl, wrongToken]} z.decl z.pub).isNone &&
          (check {s with remaining := s.remaining ++ [rival]} z.decl z.pub).isNone &&
          (check s z.decl {}).isNone &&
          (check? plan hd (.note z.before hidden) s z.decl z.pub).isNone

private theorem accepted : probe .hol && probe .isabelle := by lem_rfl

run_elab do
  for name in [``reader, ``typed, ``preserves, ``recorded, ``absent, ``accepted] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Library.Word.Installation.Unavailable.Tests
