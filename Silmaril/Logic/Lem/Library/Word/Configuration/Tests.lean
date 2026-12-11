module

import Silmaril.Logic.Lem.Library.Word.Configuration.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Default and explicit word widths at Standard source sites -/

namespace Silmaril.Logic.Lem.Library.Word.Configuration.Tests

private def byte := fixed 8 (by decide)
private def config : Configuration := ⟨byte, [8], by decide +kernel⟩

example : (dimindex.select []).isOk = false ∧ (dimindex.select [0]).isOk = false ∧
    (dimindex.select [258]).isOk = false ∧ (dimindex.select [7,7]).isOk = false ∧
    (byte.select [8,16]).isOk = false := by decide +kernel

private def accepts (t : Surface.Target) (ms : String) :=
  (Standard.linkSources t [("machine_word.lem", ms)] (profile := {words? := some config})).isOk

#guard [Surface.Target.hol, .isabelle].all fun t =>
  accepts t "type mword 'a type ty8" &&
  ["type mword 'a", "type ty0", "type ty08", "type ty8 type ty258", "type ty8 type ty16",
   "type ty8 type ty8", "type ty8 'a", "type ty8 = bool", "type ty8 = A | B",
   "type ty8 declare hol target_rep type ty8 = `16` declare isabelle target_rep type ty8 = `16`"
  ].all fun ms => !(accepts t ms)

private def missing :=
  "open import Num type mword 'a type ty8
val ocaml_inject : forall 'a. nat * natural -> mword 'a
declare ocaml target_rep function ocaml_inject = `Lem.machine_word_inject`"

private def checkMissing (t : Surface.Target) (text : String) :=
  (Standard.linkSources t [("num.lem", "type natural"), ("machine_word.lem", text)]
    (profile := {words? := some config})).map fun d =>
      let key := ["Machine_word", "ocaml_inject"]
      let b := d.development
      b.world.vacant key &&
        ((Elaboration.publicNames b.exports).unavailableAt key).map Elaboration.Signature.scheme == some ocamlInjection

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (checkMissing t missing).toOption == some true &&
  !(checkMissing t (missing.replace "nat * natural" "natural * nat")).isOk &&
  !(checkMissing t (missing ++ " val call : nat * natural -> mword ty8 let call x = ocaml_inject x")).isOk

end Silmaril.Logic.Lem.Library.Word.Configuration.Tests
