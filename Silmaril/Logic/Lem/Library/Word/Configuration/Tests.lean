module

import Silmaril.Logic.Lem.Library.Word.Configuration.Standard
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.CrossTarget.Thms
import all Silmaril.Logic.Lem.CrossTarget.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.Repr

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

/-- Both interpretations agree at the declared ty8. Their word operators
on other type arguments can still have different cardinalities. -/
private noncomputable def options (t : Surface.Target) : Standard.Profile t :=
  { words? := some (if t == .hol then ⟨dimindex, [8], by decide +kernel⟩ else config) }

open Core Shallow

private def text := [("machine_word.lem", "type ty8 type mword 'a")]
private noncomputable def linked := CrossTarget.linkSources text (profile := options)
private noncomputable def pair := linked.toOption.get (by lem_rfl)

example : linked = .ok pair := by lem_rfl
example : pair.hol.prepared.layouts = pair.isa.prepared.layouts := by lem_rfl

private def probe (D : TypeModel) := @Val 0 D Fin.elim0 (mword .bool)
private theorem hol_probe : probe pair.hol.prepared.types = BitVec (max 1 (Nat.card Bool)) := by lem_rfl
private theorem isa_probe : probe pair.isa.prepared.types = BitVec 8 := by lem_rfl

private theorem count (n : Nat) : Nat.card (BitVec n) = 2 ^ n := by
  let e : BitVec n ≃ Fin (2 ^ n) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_fin]

example : pair.hol.prepared.types ≠ pair.isa.prepared.types := by
  intro same
  have h := congrArg (fun D => Nat.card (probe D)) same
  simp [hol_probe, isa_probe, count, Nat.card_eq_fintype_card] at h

end Silmaril.Logic.Lem.Library.Word.Configuration.Tests
