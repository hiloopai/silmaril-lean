module

import all Silmaril.Logic.Lem.Library.Word.Installation.Bitwise
meta import Silmaril.Logic.Lem.Library.Word.Installation.Bitwise
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Compatibility values and reservations in the two actual prover selections -/

namespace Silmaril.Logic.Lem.Library.Word.Installation.Bitwise.Tests
open Core Elaboration CrossTarget.Scheduled
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

private def files := lem_files% [
  "num.lem" => "type int32",
  "bitwiseCompatibility.lem" => "open import Num
type word = int32
val (lxor) : word -> word -> word
declare ocaml target_rep function (lxor) = infix `lxor`
declare isabelle target_rep function (lxor) = `bitXOR`
val (lsr) : word -> word -> word
declare ocaml target_rep function (lsr) = infix `lsr`
declare isabelle target_rep function (lsr) u v = ``u `>>` (`unat` v)",
  "client.lem" => "open import BitwiseCompatibility"]

private def altered := lem_files% ["bitwiseCompatibility.lem" => "
declare isabelle target_rep function (lxor) = `bitOR`
declare isabelle target_rep function (lsr) u v = ``u `>>` v
declare hol target_rep function (lxor) = `word_xor`"]

private def probe (t : Surface.Target) : Bool :=
  match Standard.linkFiles t files.val with
  | .error _ => false
  | .ok ⟨p, b⟩ =>
    let hits := (sites b.files).filterMap fun z => do
      let .spec x .. := z.decl.val | none
      let key := z.scope.key x.val
      let hr := z.through.rules_eq.symm.trans b.files.extension.rules_eq
      let hd := z.through.types_eq.symm.trans b.files.extension.types_eq
      let locked := (unavailable p (Component.refl _) hr hd z.install).isSome
      let value := (Installation.reader p (Component.refl _) hr hd z.install).isSome
      let correct := locked == (t == .hol) && value == (t == .isabelle) &&
        locked == b.world.vacant key && value == (b.world.bodyAt key).isSome
      let wrong := Id.run do
        let [input] := altered.val | return false
        let [disj, rawShift, rival] := input.decls | return false
        let next := if x.val == "lxor" then disj else rawShift
        let sc := {z.scope with remaining := [z.decl, next]}
        let check := check? t z.install.extension
        if locked then
          let hidden := p.classes.note hr (.definition SizeOp.zeroExtend.key SizeOp.zeroExtend.qualified)
          return (check sc z.decl z.pub).isNone &&
            (check {z.scope with block := z.scope.block ++ [rival]} z.decl z.pub).isNone &&
            (check z.scope z.decl {values := [x.val]}).isNone &&
            (check? t (.note z.before hidden) z.scope z.decl z.pub).isNone
        else
          return (binding? p (Component.refl _) hr hd sc z.decl z.pub z.install.extension).isNone
      return (x.val, correct && wrong)
    b.separated && hits == [("lxor", true), ("lsr", true)]

private theorem tested : probe .hol && probe .isabelle := by lem_rfl

run_elab do
  for name in [``unavailable, ``preserves, ``Reservation.typed, ``Reservation.recorded,
      ``Reservation.absent, ``Origin.compatibility, ``tested] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Library.Word.Installation.Bitwise.Tests
