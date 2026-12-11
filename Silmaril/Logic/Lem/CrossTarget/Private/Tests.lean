module

import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.List.SplitOn.Basic
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
meta import Lean.Util.CollectAxioms

/-! # Excluded ordinary bodies are checked, never published or evaluated -/

namespace Silmaril.Logic.Lem.CrossTarget.Private.Tests
open Elaboration

-- Kernel check with both printers between the val and the OCaml body.
open scoped Shallow
private def b := lem_files% ["num.lem" => "val natPow : nat -> nat -> nat
  declare hol target_rep function natPow = infix `**`
  declare isabelle target_rep function natPow = infix `^`
  let {ocaml} natPow x y = x"]
private def h := lem_standard% b .hol
private def i := lem_standard% b .isabelle

example : (compare h i true).isOk = false := by lem_rfl
example : (Spine.checkStrict (.standard h) (.standard i)).isOk := by lem_rfl

private def injection := "val ocaml_inject : forall 'a. nat * natural -> mword 'a
declare ocaml target_rep function ocaml_inject = `Lem.machine_word_inject`"

private def source := lem_files% [
"num.lem" => "type natural type integer val integerFromNatural : natural -> integer",
"machine_word.lem" => "open import Num
type mword 'a
type ty8
class (Size 'a) val size : nat end
val ocaml_inject : forall 'a. nat * natural -> mword 'a
declare ocaml target_rep function ocaml_inject = `Lem.machine_word_inject`
val proverWordFromInteger : forall 'a. integer -> mword 'a
val wordFromInteger : forall 'a. Size 'a => integer -> mword 'a
let inline {isabelle;hol;coq} wordFromInteger i = proverWordFromInteger i
val wordFromNatural : forall 'a. Size 'a => natural -> mword 'a
declare hol target_rep function wordFromNatural = `words$n2w`
let inline {isabelle} wordFromNatural n = wordFromInteger (integerFromNatural n)
let {ocaml} wordFromNatural n = ocaml_inject (size, n)"]
private def wh := lem_standard% source .hol
private def wi := lem_standard% source .isabelle

private theorem wordAccepted : (Spine.checkStrict (.standard wh) (.standard wi)).isOk := by lem_rfl
example : (compare wh wi true).isOk = false := by lem_rfl
example : wh.development.world.vacant ["Machine_word", "ocaml_inject"] := by lem_rfl
example : wi.development.world.vacant ["Machine_word", "ocaml_inject"] := by lem_rfl

private def inspect (ss : Sources) (name : Key) : Option (Bool × Bool × Bool) := do
  let .ok h := Standard.linkSources .hol ss | none
  let .ok i := Standard.linkSources .isabelle ss | none
  let strict := Spine.checkStrict (.standard h) (.standard i)
  return ((compare h i true).isOk, strict.isOk, h.development.world.vacant name && i.development.world.vacant name)

private def machine (edit : String → String) :=
  let ss := source.val.map fun f => (f.filename, if f.filename == "machine_word.lem" then edit f.source else f.source)
  inspect ss ["Machine_word", "ocaml_inject"]

#guard machine id == some (false, true, true)
#guard machine (fun word => word.replace "(size, n)" "(true, n)") == some (false, false, true)
#guard machine (fun word => word.replace "ocaml_inject (size, n)" "wordFromNatural n") == some (false, false, true)
#guard machine (fun word => word.replace "declare ocaml target_rep function ocaml_inject = `Lem.machine_word_inject`" "") ==
  some (false, false, true)
#guard machine (fun word => word.replace "Lem.machine_word_inject" "Lem..machine_word_inject") ==
  some (false, false, true)
#guard machine (fun word => word.replace injection "" ++ "\n" ++ injection) == some (false, false, true)
#guard machine (fun word => word ++ "\nval leak : nat * natural -> mword ty8 let leak x = ocaml_inject x") == none

private def classes (early late : String) : Sources :=
  [("tag.lem", "class (Tag 'a) val tag : 'a -> bool end
class (Req 'a) val req : 'a -> bool end
" ++ early ++ "
val test : forall 'a. Tag 'a => 'a -> bool
let {hol;isabelle} test x = tag x
let {ocaml} test x = req true
" ++ late)]

private def factory := "instance (Req bool) let req x = x end"

#guard inspect (classes factory "") [] == some (false, true, true)
#guard inspect (classes "" factory) [] == some (false, false, true)
#guard inspect (classes "" "") [] == some (false, false, true)

-- An excluded body needs an instance from an unimported preceding
-- module. Both private certificates must retain the actual registration.
private def externalInstance : Sources := [
  ("base.lem", "class (Req 'a) val req : 'a -> bool end"),
  ("provider.lem", "open import Base " ++ factory),
  ("client.lem", "open import Base
    class (Tag 'a) val tag : 'a -> bool end
    val test : forall 'a. Tag 'a => 'a -> bool
    let {hol;isabelle} test x = tag x
    let {ocaml} test x = req true")]

#guard Id.run do
  let .ok h := Standard.linkSources .hol externalInstance | return false
  let .ok i := Standard.linkSources .isabelle externalInstance | return false
  let some (_, ⟨l, .value (.plain (.only [.ocaml]) b)⟩) := (declarations (Spine.standard h).source.inputs).getLast? | return false
  let some (_, rhs) := bindingRhs b | return false
  let .ok p := checkPair (.standard h) (.standard i) ["Client", "test"] l rhs | return false
  return (p.val.1.scope.visible.modules.lookup "Provider").isNone &&
    p.val.1.instances.map (fun (k, r) => (k.dropLast, r.cls.path)) == [(["Provider"], ["Base", "Req"])]

-- Equal ordered factories across selections do not prove that an
-- unimported instance preserves this definition's earlier translation.
#guard match linkSources Examples.hiddenSources true with
  | .error _ => false
  | .ok d => (Spine.checkStrict (.standard d.hol) (.standard d.isa)).isOk &&
      !(Spine.checkFinal (.standard d.hol) (.standard d.isa) ["Client", "answer"]).isOk

run_elab do
  for name in [``wordAccepted, ``Spine.checkStrict, ``Spine.Strict.excluded, ``Private.Body.atSource,
      ``Private.Body.preceded, ``Private.Body.foreignPreceded, ``view_fresh, ``view_hidden, ``Spine.Replay.denotes,
      ``Private.Pair.factories, ``Factories.Table.derivable_iff, ``Factories.Table.exists_selected_iff,
      ``Factories.Table.selected_iff] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.CrossTarget.Private.Tests
