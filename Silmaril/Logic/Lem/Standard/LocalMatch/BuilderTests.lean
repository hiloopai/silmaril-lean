module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Init.Control.State
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Checked operand types and destructuring lets across three imported modules -/

namespace Silmaril.Logic.Lem.Standard.LocalMatch.BuilderTests
open Core Elaboration
open scoped Shallow

-- Two original expressions from machineDefInstructionSemantics.lem,
-- lines 603 and 1325 (NOTICES/Lem/LICENSE). Local types and operations
-- isolate the constraints. The state producer below shadows its own input.
private def files := lem_files% [
  "num.lem" => "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natAdd : nat -> nat -> nat
class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
instance (NumAdd nat) let (+) = natAdd end
val natMult : nat -> nat -> nat
class (NumMult 'a) val ( * ) : 'a -> 'a -> 'a end
instance (NumMult nat) let ( * ) = natMult end",
  "types.lem" => "open import Num
type ppc_reg = CRBit of nat | Other
type reg = PPC_reg of ppc_reg
type code = Add | Sub
let intToV (x : nat) = x
val op : code -> nat -> nat -> nat
let op c x y = natAdd x y
type action = Store of bool * bool
type state = <| remaining : list action; flag : bool |>
let empty = <| remaining = []; flag = false |>
let next x = (x, if x then false else true)",
  "ins.lem" => "open import Num Types
let ppc_bitreg cr bit = PPC_reg (CRBit (32+4*cr+bit))
let succeeding_instruction_address a = op Add a (intToV 4)
let build x r =
  let (a,x) = next x in
  let (b,y) = next x in
  (<|empty with remaining = [Store r a;Store r b]|>, y)",
  "consumer.lem" => "open import Num Types Ins
assert address : match succeeding_instruction_address 13 with 17 -> true | _ -> false end
assert bit : match ppc_bitreg 5 3 with PPC_reg (CRBit 55) -> true | _ -> false end
val read : bool -> bool -> bool
let read x r =
  let (s,k) = build x r in
  match s.remaining with
  | [Store _ a;Store r b] -> if r then b else a
  | _ -> false end
assert first : read true false
assert second : read true true"]

private def inspect (t : Surface.Target) : Check Bool :=
  (linkFiles t files.val).map fun ⟨_, b⟩ =>
    let exported := fun x ty =>
      let key := ["Ins", x]
      (Shallow.value? b key ⟨0, ty⟩).isSome && (b.world.bodyAt key).isSome
    let nominal := Library.Scalar.atom ["Types"]
    exported "ppc_bitreg" (.arr .nat (.arr .nat (nominal "reg"))) &&
      exported "succeeding_instruction_address" (.arr .nat .nat) &&
      exported "build" (.arr .bool (.arr .bool (.prod (nominal "state") .bool))) &&
      b.claims.length == 4

example : inspect .hol = .ok true ∧ inspect .isabelle = .ok true :=
  ⟨by lem_rfl, by lem_rfl⟩

private def sources {ss} (_ : Shallow.Parsed ss) := ss

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let run := fun a b =>
    let ss := (sources files).map fun (n,s) => (n, s.replace a b)
    (linkSources t ss).toOption.map fun d => d.development.claims.map Claim.run
  run "4*cr" "4*cr" == some [true,true,true,false] &&
    run "4*cr" "5*cr" == some [true,false,true,false] &&
    run "(a,x)" "(a,z)" == some [true,true,true,true] &&
    [("intToV 4", "intToV false"), ("4*cr", "4*unknown"),
     ("instance (NumMult nat) let ( * ) = natMult end", ""),
     ("(a,x) = next x", "(a,x) = next a"), ("(a,x)", "(a,a)"),
     ("(a,x)", "(a,x,z)")].all fun (a,b) => (run a b).isNone

end Silmaril.Logic.Lem.Standard.LocalMatch.BuilderTests
