module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

@[expose] public section

/-! # The numeric lane: scalar method intrinsics

`type_unary_intrinsic_call` and `type_binary_intrinsic_call` of `src/lib-wax/typing.ml`
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) for the scalar methods `e.m(…)`:
`clz`, `ctz`, `popcnt`, `extend8_s`, `extend16_s`, `abs`, `ceil`, `floor`, `trunc`,
`nearest`, `sqrt`, `to_bits`, `from_bits` (no arguments) and `rotl`, `rotr`, `min`,
`max`, `copysign` (one argument). A flexible receiver is settled to the method's
family. The numeric owner (the integrator) owns this lane.

The lane declines everything else, without changing state:
* other method names (array, memory, SIMD, continuation methods);
* tail calls (`become e.m(…)`, which belongs to the calls lane);
* a receiver that is a reference. A struct with a function field of that name is
  called as `call_ref` by the calls lane, so the receiver is elaborated, then the state
  is restored.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Methods

open Elab

def isRefT : InferredType → Bool
  | .valtype ⟨.ref _, _⟩ | .null | .unknownRef => true
  | _ => false

def elabMethod (h : Hooks) (loc : Loc) (recv : Instr Loc) (meth : Ident) (args : List (Instr Loc)) :
    ElabM (Option TypedInstr) := do
  let wrap (f' : TypedInstr) (args' : List TypedInstr) (cells : Array Cell) : TypedInstr :=
    .mk (.call f' args') ⟨cells, loc⟩ {}
  let unary := ["clz", "ctz", "popcnt", "extend8_s", "extend16_s", "abs", "ceil", "floor",
    "trunc", "nearest", "sqrt", "to_bits", "from_bits"]
  let binary := ["rotl", "rotr", "min", "max", "copysign"]
  if unary.contains meth.desc && args.isEmpty then
    let saved ← get
    let r' ← h.elabInstr recv
    let c ← one r'
    if isRefT (← getT c) then set saved; return none
    let t ← getT c
    let res ← match t, meth.desc with
      | .valtype ⟨.i32, _⟩, "from_bits" => fresh (.valtype f32)
      | .valtype ⟨.i64, _⟩, "from_bits" => fresh (.valtype f64)
      | .valtype ⟨.f32, _⟩, "to_bits" => fresh (.valtype i32)
      | .valtype ⟨.f64, _⟩, "to_bits" => fresh (.valtype i64)
      | .float, "to_bits" | .number, "to_bits" | .largeInt, "to_bits" | .unknown, "to_bits" => do
        setT c (.valtype f64); fresh (.valtype i64)
      | .number, "from_bits" | .int, "from_bits" | .unknown, "from_bits" => do
        setT c (.valtype i32); fresh (.valtype f32)
      | .largeInt, "from_bits" => do setT c (.valtype i64); fresh (.valtype f64)
      | t, m =>
        if ["clz", "ctz", "popcnt", "extend8_s", "extend16_s"].contains m then
          if t == .number || t == .unknown then do setT c .int; pure c
          else if t == .largeInt then do setT c (.valtype i64); pure c
          else if t == .int || isIntVT t then pure c
          else fail meth.loc s!"`{m}` needs an integer receiver"
        else if ["to_bits", "from_bits"].contains m then fail meth.loc s!"invalid receiver for `{m}`"
        else
          if t == .number || t == .unknown || t == .largeInt then do setT c .float; pure c
          else if t == .float || isFloatVT t then pure c
          else fail meth.loc s!"`{m}` needs a float receiver"
    return some (wrap (.mk (.structGet r' meth) ⟨#[], loc⟩ {}) [] #[res])
  else if binary.contains meth.desc then
    let saved ← get
    let r' ← h.elabInstr recv
    if isRefT (← getT (← one r')) then set saved; return none
    let args' ← args.mapM h.elabInstr
    let [a'] := args' | fail loc s!"`{meth.desc}` takes one argument"
    let c1 ← one r'
    let c2 ← one a'
    let isInt := meth.desc == "rotl" || meth.desc == "rotr"
    let t1 ← getT c1
    let t2 ← getT c2
    if t1.isAbstract && t2.isAbstract then mergeT c1 c2 (if isInt then .int else .float)
    else
      if t1.isAbstract then mergeT c1 c2 t2
      else if t2.isAbstract then mergeT c1 c2 t1
      if isInt then checkInt meth.loc c1 c2 else checkFloat meth.loc c1 c2
    return some (wrap (.mk (.structGet r' meth) ⟨#[], loc⟩ {}) [a'] #[c1])
  else return none

def elabLane (h : Hooks) (i : Instr Loc) : ElabM (Option TypedInstr) :=
  match i.desc with
  | .call ⟨.structGet recv meth, floc, _⟩ args => elabMethod h floc recv meth args
  | _ => pure none

def lane : ElabLane := { name := "numeric methods", run := elabLane }

end Silmaril.Wasm.Wax.Full.Elab.Methods
