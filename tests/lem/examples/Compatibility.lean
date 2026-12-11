module

import Lean.Data.Json
meta import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
import Silmaril.Logic.Lem.Library.Word.Laws
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex
import all Init.Data.Order.Factories
import Silmaril.Logic.Lem.Shallow.Batch
import Silmaril.Logic.Lem.Reconstruction.Meaning.Thms
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Replay

/-! # Two complete PPC example sources in a reduced import environment

[BitwiseCompatibility](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/bitwiseCompatibility.lem)
and [MachineDefFreshIds](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefFreshIds.lem)
are unchanged, including the comments. See NOTICES/Lem/LICENSE.
Num, Basic_classes and MachineDefUtils are declaration slices.
The second batch also uses a slice of MachineDefValue.
Pervasives_extra is a local re-export. Test and Alloc are new clients.
The last assertion in each is deliberately false.
-/

namespace Silmaril.Logic.Lem.Tests.Compatibility
open Elaboration Shallow Reconstruction Library.Word
open scoped Shallow
set_option maxRecDepth 16384
set_option Elab.async false

lem_file num "num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
class ( NumAdd 'a )\x20
  val (+) [`numAdd`] : 'a -> 'a -> 'a
end
type int32\x20
val natFromNumeral : numeral -> nat
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end
val natLess : nat -> nat -> bool
val natAdd : nat -> nat -> nat
instance (NumAdd nat)
  let (+) = natAdd
end
val int32Less : int32 -> int32 -> bool
val int32FromNat : nat -> int32
"

lem_file basic "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( Ord 'a )\x20
  val compare                 : 'a -> 'a -> ordering
  val (<)  [`isLess`]         : 'a -> 'a -> bool
  val (<=) [`isLessEqual`]    : 'a -> 'a -> bool
  val (>)  [`isGreater`]      : 'a -> 'a -> bool
  val (>=) [`isGreaterEqual`] : 'a -> 'a -> bool\x20
end
"

lem_file prelude "pervasives_extra.lem" => "include import Basic_classes Num"

lem_file utils "machineDefUtils.lem" => "open import Pervasives_extra
let compare_num n1 n2 =\x20
 if n1 < n2 then LT
 else if n1 > n2 then GT
 else EQ
"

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

lem_file fresh "machineDefFreshIds.lem" => "open import Pervasives_extra

(*========================================================================*)
(*                                                                        *)
(*                ppcmem executable model                                 *)
(*                                                                        *)
(*          Susmit Sarkar, University of Cambridge                        *)
(*          Peter Sewell, University of Cambridge                         *)
(*          Jade Alglave, Oxford University                               *)
(*          Luc Maranget, INRIA Rocquencourt                              *)
(*                                                                        *)
(*  This file is copyright 2010,2011 Institut National de Recherche en    *)
(*  Informatique et en Automatique (INRIA), and Susmit Sarkar, Peter      *)
(*  Sewell, and Jade Alglave.                                             *)
(*                                                                        *)
(*  All rights reserved.                                                  *)
(*                                                                        *)
(*                                                                        *)
(*                                                                        *)
(*                                                                        *)
(*                                                                        *)
(*========================================================================*)

(* emacs fontification -*-caml-*- *)

(*: \\section{Fresh Identifiers} :*)

(*: Generation of fresh ids, for flexible unification variables, events, and instruction instances. :*)

open import MachineDefUtils

type flexsym = nat
type ioid = nat

let compare_flexsym = compare_num

type id_state =\x20
    <| flexsym_state : flexsym;
    ioid_state : ioid;
  |>

let initial_id_state =\x20
  <| flexsym_state = 0; ioid_state = 0 |>

let gen_ioid ist =\x20
  (ist.ioid_state, <| ist with ioid_state = ist.ioid_state + 1 |>)

let gen_flexsym ist =\x20
  (ist.flexsym_state, <| ist with flexsym_state = ist.flexsym_state + 1 |>)
"

lem_file client "test.lem" => "open import Pervasives_extra MachineDefFreshIds BitwiseCompatibility

let next s = match gen_ioid s with (n,t) -> t end
let fresh s = match gen_flexsym s with (n,t) -> t end
let third = next (fresh (next initial_id_state))

assert advanced : natLess 1 third.ioid_state
assert independent : natLess third.flexsym_state 2
assert unchanged : natLess initial_id_state.ioid_state 1
assert high : int32Less ((int32FromNat third.ioid_state) lsl (int32FromNat 30)) (int32FromNat 0)
assert signed : int32Less (((int32FromNat 1) lsl (int32FromNat 31)) asr (int32FromNat 32)) (int32FromNat 0)
assert unsigned : int32Less (((int32FromNat 1) lsl (int32FromNat 31)) lsr (int32FromNat 32)) (int32FromNat 0)"

def imports := ((((original.append fresh).append utils).append prelude).append basic).append num
def inputs := client.append imports

private def labels {w} (c : Claim w) := (c.key, c.kind)

private def names : List Key :=
  [["Test", "advanced"], ["Test", "independent"], ["Test", "unchanged"],
    ["Test", "high"], ["Test", "signed"], ["Test", "unsigned"]]

def inspect {fs : List Surface.File}
    (a : Σ p : Standard.Prepared .isabelle, DevelopmentWith p.rules p.types fs) :=
  let b := eraseBuild a.2
  let supplied := bitOps.all (fun o => b.chain.jobs.any (Agreement.declares .isabelle (.compat32 o)))
  (supplied, b.order.map (·.filename), a.2.claims.map labels)

def checks : Bool × List String × List (Key × Surface.ClaimKind) :=
  (true, ["basic_classes.lem", "num.lem", "pervasives_extra.lem", "bitwiseCompatibility.lem",
    "machineDefUtils.lem", "machineDefFreshIds.lem", "test.lem"],
    names.map (fun k => (k, .assertion)))

theorem certificate : (Standard.linkFiles .isabelle inputs.val).map inspect = .ok checks := by lem_rfl

def Meaning {ss} (d : Standard.Linked .isabelle ss) : Prop :=
  let b := eraseBuild d.development
  b.standard d.prepared (parseSources_iff.mp d.source.parsed) (build_typed d.development) = d ∧
  b.order.map (·.filename) = checks.2.1 ∧
  d.development.claims.map labels = checks.2.2 ∧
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

/-- Every named assertion projects to an actual sentence. Both induced
institutions interpret it by the same designated Boolean result. -/
theorem Meaning.assertions {ss} {d : Standard.Linked .isabelle ss} (h : Meaning d)
    {k} (named : k ∈ names) :
    let a := d.development
    ∃ c ∈ a.claims, c.key = k ∧ c.kind = .assertion ∧
      goal c.obligation ∈ ((eraseBuild a).link (build_typed a)).goals ∧
      (goal c.obligation).2.sentence? = some c.obligation.sentence ∧
      (∀ V, ((Development.hol4 V).I.obj d.signature).Entails ∅
        (HOL4.FromLem.Family.sentence V c.obligation.sentence) ↔ c.run = true) ∧
      ((Development.isabelle.I.obj d.signature).Entails ∅
        (ToIsabelle.translate c.obligation.sentence) ↔ c.run = true) := by
  have mem : (k, Surface.ClaimKind.assertion) ∈ d.development.claims.map labels := by
    rw [h.2.2.1]
    exact List.mem_map_of_mem named
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp mem
  exact ⟨c, hc, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2, concrete_targets d.development hc⟩

def shift (o : Shift) := Symbol.compat32 (.shift o)

def readShift {ss} (d : Standard.Linked .isabelle ss) (o : Shift)
    (hd : d.development.world.types = (Standard.wordProfile d.prepared.size).types d.prepared.types)
    (c : d.development.world.frag.Const (shift o).scheme) : BitVec 32 → BitVec 32 → BitVec 32 :=
  d.development.world.frame.runtimeAt hd _ c Fin.elim0

/-- The two installed functions agree on exactly these argument pairs,
including shift counts greater than the width. -/
theorem right_shifts_eq_iff :
    ∃ d : Standard.Linked .isabelle (sourcesOf inputs), Standard.linkSources .isabelle (sourcesOf inputs) = .ok d ∧
    ∃ hd a r,
      d.development.world.lookup ["BitwiseCompatibility", "asr"] = some ⟨(shift .arithmetic).scheme, a⟩ ∧
      d.development.world.lookup ["BitwiseCompatibility", "lsr"] = some ⟨(shift .right).scheme, r⟩ ∧
      ∀ x k : BitVec 32, readShift d .arithmetic hd a x k = readShift d .right hd r x k ↔
        k.toNat = 0 ∨ x.msb = false := by
  obtain ⟨d, ok, _, _, _, ops⟩ := verified
  obtain ⟨hd, a, ha, va⟩ := ops (.shift .arithmetic)
  obtain ⟨_, r, hr, vr⟩ := ops (.shift .right)
  refine ⟨d, ok, hd, a, r, ha, hr, fun x k => ?_⟩
  have arith : readShift d .arithmetic hd a x k = Shift.arithmetic.run x k.toNat :=
    congrFun (congrFun (va Fin.elim0) x) k
  have logical : readShift d .right hd r x k = Shift.right.run x k.toNat :=
    congrFun (congrFun (vr Fin.elim0) x) k
  rw [arith, logical]
  constructor
  · intro eq
    by_cases h : k.toNat = 0
    · exact Or.inl h
    right
    have high := congrArg (fun v : BitVec 32 => v.getLsbD 31) eq
    rw [Shift.bit _ _ _ 31 (by decide), Shift.bit _ _ _ 31 (by decide)] at high
    simpa only [show ¬ k.toNat + 31 < 32 by omega, ↓reduceIte,
      BitVec.getLsbD_of_ge x (k.toNat + 31) (by omega)] using high
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [Shift.bit _ _ _ i hi, Shift.bit _ _ _ i hi]
    by_cases inRange : k.toNat + i < 32
    · simp only [inRange, ↓reduceIte]
    rcases h with hk | hx
    · omega
    · simp only [inRange, ↓reduceIte, hx, BitVec.getLsbD_of_ge x (k.toNat + i) (by omega)]

-- Observe these particular claims separately from the kernel certificate.
#guard ((Standard.linkFiles .isabelle inputs.val).toOption.map
  (fun d => d.2.claims.map Claim.run)) == some [true, true, true, true, true, false]

#guard ((Standard.linkFiles .hol imports.val).toOption.map
  (fun d => d.2.exports.unavailable.length)) == some 7
#guard !(Standard.linkFiles .hol inputs.val).isOk

-- These are lines 1, 33–39, 52–54 and 56–58 of MachineDefValue at the same pin.
lem_file allocation "machineDefValue.lem" => "open import Pervasives_extra
open import MachineDefUtils
open import MachineDefFreshIds
open import BitwiseCompatibility

type cst =\x20
  | Concrete of word
  | Symbolic of string
type value =
  | Rigid of cst
  | Flexible of flexsym
let fresh_var () ist =
  let (f,ist') = gen_flexsym ist in
  (Flexible f,ist')
"

lem_file calls "alloc.lem" => "open import Pervasives_extra MachineDefFreshIds MachineDefValue

let state = match gen_ioid initial_id_state with (_,t) -> t end
let once = match fresh_var () state with (_,t) -> t end
let again = fresh_var () once
assert supplied : match again with (Flexible n,_) -> natLess 0 n | _ -> false end
assert advanced : match again with (_,t) -> natLess 1 t.flexsym_state end
assert separate : match again with (_,t) -> natLess 1 t.ioid_state end
"

def allocating := allocation.append imports
def observed := calls.append allocating

def allocationType : Core.Ty 0 :=
  let state := Library.Scalar.atom ["MachineDefFreshIds"] "id_state"
  let value := Library.Scalar.atom ["MachineDefValue"] "value"
  .arr Library.Scalar.unit (.arr state (.prod value state))

def allocated (t : Surface.Target) :=
  (Standard.linkFiles t allocating.val).map fun d =>
    (d.2.world.lookup ["MachineDefValue", "fresh_var"]).map Sigma.fst

-- Compare only the monotypes. Two equal nullary argument vectors need
-- not be definitionally equal as functions out of Fin 0.
private def matchesType : Core.Scheme → Bool
  | ⟨0, ty⟩ => decide (ty = allocationType)
  | _ => false

private theorem readType {r : Check (Option Core.Scheme)}
    (h : r.toOption.join.any matchesType = true) : r = .ok (some ⟨0, allocationType⟩) := by
  rcases r with _ | (_ | ⟨_ | n, ty⟩) <;> try contradiction
  have eq : ty = allocationType := of_decide_eq_true h
  rw [eq]

theorem fresh_export : allocated .isabelle = .ok (some ⟨0, allocationType⟩) :=
  readType (by lem_rfl)

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (allocated t).toOption.join.any matchesType &&
  ((Standard.linkFiles t observed.val).toOption.map
    (fun d => d.2.claims.map Claim.run)) == some [true, true, false]

run_elab do
  for name in [``Origin.compatibility, ``Chain.jobs_append, ``Batch.source_word, ``verified, ``Meaning.assertions,
      ``right_shifts_eq_iff, ``fresh_export] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Tests.Compatibility

open Silmaril.Logic.Lem Silmaril.Logic.Lem.Tests.Compatibility in
/-- Supply the exact client texts and named observations to the optional pinned replay. -/
public def main : IO Unit := do
  let namesAndValues := fun t fs =>
    (Standard.linkFiles t fs).toOption.map fun d => d.2.claims.map fun c => (c.key, c.run)
  IO.println (Lean.Json.mkObj [
    ("sources", Lean.toJson (sourcesOf observed ++ sourcesOf client)),
    ("shifts", Lean.toJson (namesAndValues .isabelle inputs.val)),
    ("allocation", Lean.toJson (namesAndValues .isabelle observed.val)),
    ("holAllocation", Lean.toJson (namesAndValues .hol observed.val))]).compress
