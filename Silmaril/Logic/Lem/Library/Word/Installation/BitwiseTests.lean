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
      return (x.val, correct)
    b.separated && hits == [("lxor", true), ("lsr", true)]

private theorem tested : probe .hol && probe .isabelle := by lem_rfl

end Silmaril.Logic.Lem.Library.Word.Installation.Bitwise.Tests
