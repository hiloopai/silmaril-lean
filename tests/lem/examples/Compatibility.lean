module

meta import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex
import all Init.Data.Order.Factories
import Silmaril.Logic.Lem.Shallow.Batch
import Silmaril.Logic.Lem.Reconstruction.Meaning.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Replay

/-! # The complete PPC compatibility source in a reduced import environment

[BitwiseCompatibility](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/bitwiseCompatibility.lem)
is unchanged, including the comments. See NOTICES/Lem/LICENSE.
Num is a declaration slice, Pervasives_extra a local re-export, and
Test a new client. The last assertion is deliberately false.
-/

namespace Silmaril.Logic.Lem.Tests.Compatibility
open Elaboration Shallow Reconstruction Library.Word
open scoped Shallow
set_option maxRecDepth 16384
set_option Elab.async false

lem_file num "num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
type int32\x20
val natFromNumeral : numeral -> nat
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end
val int32Less : int32 -> int32 -> bool
val int32FromNat : nat -> int32
"

lem_file prelude "pervasives_extra.lem" => "include import Num"

lem_file original "bitwiseCompatibility.lem" => "(*=============================================================*)
(*               ppcmem executable model                       *)
(*                                                             *)
(*         Ohad Kammar, University of Cambridge                *)
(*                                                             *)
(*                                                             *)
(*  This is a temporary solution: these bindings should        *)
(*  maintain the original ppcmem behaviour. However, once      *)
(*  the port completes and it passes regression tests, these   *)
(*  bindings should be turned into more accurate description of*)
(*  bitwise, e.g., by hard-coding word size somewhere.         *)
(*=============================================================*)

open import Pervasives_extra

type word = int32

val (land) : word -> word -> word
declare ocaml    target_rep function (land) = infix `land`
declare isabelle target_rep function (land) = `bitAND`

val (lor) : word -> word -> word
declare ocaml    target_rep function (lor) = infix `lor`
declare isabelle target_rep function (lor) = `bitOR`

val (lxor) : word -> word -> word
declare ocaml    target_rep function (lxor) = infix `lxor`
declare isabelle target_rep function (lxor) = `bitXOR`

val lnot : word -> word
declare ocaml    target_rep function lnot = `lnot`
declare isabelle target_rep function lnot = `bitNOT`

val (lsl) : word -> word -> word
declare ocaml    target_rep function (lsl) = infix `lsl`
declare isabelle target_rep function (lsl) u v =  ``u `<<`  (`unat` v)

val (lsr) : word -> word -> word
declare ocaml    target_rep function (lsr) = infix `lsr`
declare isabelle target_rep function (lsr) u v = ``u `>>` (`unat` v)

val (asr) : word -> word -> word
declare ocaml    target_rep function (asr) = infix `asr`
declare isabelle target_rep function (asr) u v = ``u `>>>` (`unat` v)


"

lem_file client "test.lem" => "open import Pervasives_extra BitwiseCompatibility
assert high : int32Less ((int32FromNat 1) lsl (int32FromNat 31)) (int32FromNat 0)
assert signed : int32Less (((int32FromNat 1) lsl (int32FromNat 31)) asr (int32FromNat 32)) (int32FromNat 0)
assert unsigned : int32Less (((int32FromNat 1) lsl (int32FromNat 31)) lsr (int32FromNat 32)) (int32FromNat 0)"

def imports := (original.append prelude).append num
def inputs := client.append imports

def inspect {fs : List Surface.File}
    (a : Σ p : Standard.Prepared .isabelle, DevelopmentWith p.rules p.types fs) :=
  let b := eraseBuild a.2
  let supplied := bitOps.all (fun o => b.chain.jobs.any (Agreement.declares .isabelle (.compat32 o)))
  (supplied, b.order.map (·.filename), a.2.claims.map (·.key))

def checks : Bool × List String × List Key :=
  (true, ["num.lem", "pervasives_extra.lem", "bitwiseCompatibility.lem", "test.lem"],
    [["Test", "high"], ["Test", "signed"], ["Test", "unsigned"]])

theorem certificate : (Standard.linkFiles .isabelle inputs.val).map inspect = .ok checks := by lem_rfl

def Meaning {ss} (d : Standard.Linked .isabelle ss) : Prop :=
  let b := eraseBuild d.development
  b.standard d.prepared (parseSources_iff.mp d.source.parsed) (build_typed d.development) = d ∧
  b.order.map (·.filename) = checks.2.1 ∧
  d.development.claims.map (·.key) = checks.2.2 ∧
  ∀ o : BitOp, (Symbol.compat32 o).Realized d.prepared.backend
    (Standard.wordProfile d.prepared.size) d.prepared.types b.world.frame

private theorem allOps (o : BitOp) : o ∈ bitOps := by
  cases o with
  | neg => decide
  | logic l => cases l <;> decide
  | shift k => cases k <;> decide

private theorem recover {ss} (batch : Parsed ss)
    (h : (Standard.linkFiles .isabelle batch.val).map inspect = .ok checks) :
    ∃ d : Standard.Linked .isabelle ss, Standard.linkSources .isabelle ss = .ok d ∧ Meaning d := by
  have acc : (Standard.linkFiles .isabelle batch.val).toOption.isSome := by
    cases eq : Standard.linkFiles .isabelle batch.val <;> simp_all [Except.map, Except.toOption]
  let d := batch.standard .isabelle acc
  have ok := batch.standard_ok acc
  rw [(success _ acc).property] at h
  have tab : inspect ⟨d.prepared, d.development⟩ = checks := Except.ok.inj h
  obtain ⟨on, order, keys⟩ := (Prod.mk.inj tab).imp_right Prod.mk.inj
  refine ⟨d, ok, (Batch.standard_eq _ _ _ d.source).mpr rfl, order, keys, fun o => ?_⟩
  have got := List.all_eq_true.mp on o (allOps o)
  obtain ⟨j, hj, hj'⟩ := List.any_eq_true.mp got
  unfold Agreement.declares at hj'
  split at hj'
  · obtain ⟨rfl, key⟩ := of_decide_eq_true hj'
    exact ((eraseBuild d.development).source_word (p := d.prepared) (parseSources_iff.mp d.source.parsed)
      (build_typed d.development) hj key).2
  · cases hj'

def sourcesOf {ss} (_ : Parsed ss) := ss

theorem verified : ∃ d : Standard.Linked .isabelle (sourcesOf inputs),
    Standard.linkSources .isabelle (sourcesOf inputs) = .ok d ∧ Meaning d := recover inputs certificate

run_elab do
  for name in [``Origin.compatibility, ``Chain.jobs_append, ``Batch.source_word, ``verified] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

-- Observe these particular claims separately from the kernel certificate.
#guard ((Standard.linkFiles .isabelle inputs.val).toOption.map
  (fun d => d.2.claims.map Claim.run)) == some [true, true, false]

#guard ((Standard.linkFiles .hol imports.val).toOption.map
  (fun d => d.2.exports.unavailable.length)) == some 7
#guard !(Standard.linkFiles .hol inputs.val).isOk

end Silmaril.Logic.Lem.Tests.Compatibility
