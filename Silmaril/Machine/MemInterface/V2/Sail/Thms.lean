module

public import Silmaril.Machine.MemInterface.V2.Sail.Defs
public import Silmaril.Machine.MemInterface.V2.X86.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Correctness

/-!
# V2 Sail memory dialect lowering

Lowering preserves the declared types of a well-typed block. The execution
equivalences apply even to malformed inputs and failing reads and writes.

The x86 example loads a byte, writes it back and issues an `mfence`. The
handler models a single deterministic memory state. These results concern
sequential execution only and make no claims about x86-TSO or reordering.
-/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width)
open Silmaril.Machine.MemInterface.V2.X86

/-! ## Re-exported correctness theorems -/

/-- A well-typed source block lowers to a term of the declared result type. -/
theorem MemBlock.toLambdaSSA_hasType
    {cfg : V2.Config} {hAddr : 0 < cfg.addrSize} {Γ : List (Ty Width)} {out : Ty Width}
    {block : MemBlock cfg} (h : block.WellTyped cfg hAddr Γ out) :
    letI := MemOp.signature cfg hAddr
    Tm.HasType Γ (block.toLambdaSSA cfg) out :=
  Silmaril.Proofs.Machine.MemInterface.V2.Sail.MemBlock.toLambdaSSA_hasType h

/-- The single exit of the lowered region expects the source block's result type. -/
theorem MemBlock.toRegion_hasType
    {cfg : V2.Config} {hAddr : 0 < cfg.addrSize} {Γ : List (Ty Width)} {out : Ty Width}
    {block : MemBlock cfg} (h : block.WellTyped cfg hAddr Γ out) :
    letI := MemOp.signature cfg hAddr
    Region.HasType Γ (block.toRegion cfg) [out] :=
  letI := MemOp.signature cfg hAddr
  .br rfl (MemBlock.toLambdaSSA_hasType h)

/-- `instrMem` agrees with `MemOp.run` on every input, oracle, and state. -/
theorem instrMem_iff (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (op : MemOp cfg) (arg : Value Atom) (s : σ)
    (result : Value Atom) (s' : σ) :
    instrMem cfg hAddr step op arg s result s' ↔
    MemOp.run cfg hAddr step op arg s = some (result, s') :=
  Silmaril.Proofs.Machine.MemInterface.V2.Sail.instrMem_iff
    cfg hAddr step op arg s result s'

/-- Evaluating the LambdaSSA lowering of a `MemBlock` is equivalent to running
the block's sequential denotation. -/
theorem MemBlock.toLambdaSSA_eval_iff
    (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (env : Env Atom) (block : MemBlock cfg)
    (s : σ) (result : Value Atom) (s' : σ) :
    Tm.Eval (instrMem cfg hAddr step) env (block.toLambdaSSA cfg) s result s' ↔
    block.denote cfg hAddr step env s = some (result, s') :=
  Silmaril.Proofs.Machine.MemInterface.V2.Sail.MemBlock.toLambdaSSA_eval_iff
    cfg hAddr step env block s result s'

/-- A `MemBlock` region exits at label 0 with the block's denotation. -/
theorem MemBlock.toRegion_eval_iff
    (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (env : Env Atom) (block : MemBlock cfg)
    (s : σ) (label : Nat) (result : Value Atom) (s' : σ) :
    Region.Eval (instrMem cfg hAddr step) env (block.toRegion cfg) s label result s' ↔
    label = 0 ∧ block.denote cfg hAddr step env s = some (result, s') :=
  Silmaril.Proofs.Machine.MemInterface.V2.Sail.MemBlock.toRegion_eval_iff
    cfg hAddr step env block s label result s'

/-! ## x86 concrete fixture -/

/-- The standard x86-64 address size is 64 bits, so the positivity side condition
holds. -/
theorem x86_addrSize_pos : 0 < x86Config.addrSize := by decide

/-- Load a byte and store it at the same address. After the load, index zero
holds the byte and index one holds the original address. Return the fence's
unit result. -/
@[expose] def x86LoadStoreFence : MemBlock x86Config :=
  .letLoad readAcc () 0 <|
  .letStore writeAcc () 1 0 <|
  .letFence .mfence <|
  .yield 0

/-- The source block expects a single address argument. -/
theorem x86LoadStoreFence_wellTyped :
    x86LoadStoreFence.WellTyped x86Config x86_addrSize_pos
      [Ty.base Silmaril.Sail.BitVec.w64] .unit :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The lowered block takes a 64-bit address and exits with a unit value. -/
theorem x86LoadStoreFence_hasType :
    letI := MemOp.signature x86Config x86_addrSize_pos
    Region.HasType [Ty.base Silmaril.Sail.BitVec.w64]
      (x86LoadStoreFence.toRegion x86Config) [.unit] :=
  MemBlock.toRegion_hasType x86LoadStoreFence_wellTyped

/-- Evaluating the lowering of `x86LoadStoreFence` via LambdaSSA is equivalent
to its sequential denotation under any deterministic memory oracle. -/
theorem x86LoadStoreFence_eval_iff {σ : Type} (step : MemStep x86Config σ)
    (env : Env Atom) (s : σ) (result : Value Atom) (s' : σ) :
    Tm.Eval (instrMem x86Config x86_addrSize_pos step) env
      (x86LoadStoreFence.toLambdaSSA x86Config) s result s' ↔
    x86LoadStoreFence.denote x86Config x86_addrSize_pos step env s =
      some (result, s') :=
  MemBlock.toLambdaSSA_eval_iff x86Config x86_addrSize_pos step env
    x86LoadStoreFence s result s'

/-- The region exits at label 0. -/
theorem x86LoadStoreFence_region_eval_iff {σ : Type} (step : MemStep x86Config σ)
    (env : Env Atom) (s : σ) (label : Nat) (result : Value Atom) (s' : σ) :
    Region.Eval (instrMem x86Config x86_addrSize_pos step) env
      (x86LoadStoreFence.toRegion x86Config) s label result s' ↔
    label = 0 ∧
    x86LoadStoreFence.denote x86Config x86_addrSize_pos step env s =
      some (result, s') :=
  MemBlock.toRegion_eval_iff x86Config x86_addrSize_pos step env
    x86LoadStoreFence s label result s'

/-! ### Execution examples

Record commands newest first. A successful load supplies the byte 0xa5.
The expected trace checks the address, the stored byte and the barrier.
-/

private abbrev Trace := List (V2.Cmd x86Config)

private def traceStep (abortRead abortWrite : Bool) : MemStep x86Config Trace
  | c@(.read ..), log =>
      (if abortRead then .error () else .ok ⟨fun _ => 0xa5, fun _ => false⟩, c :: log)
  | c@(.write ..), log => (if abortWrite then .error () else .ok (), c :: log)
  | c@(.barrier _), log => ((), c :: log)

private def addressEnv : Env Atom :=
  extend (fun _ => .unit) (.atom ⟨Silmaril.Sail.BitVec.w64, 42#64⟩)

private def expectedTrace : Trace :=
  [.barrier .mfence, .write 1 0 ⟨writeAcc, 42#64, ()⟩ (fun _ => 0xa5) Fin.elim0,
   .read 1 0 ⟨readAcc, 42#64, ()⟩]

private theorem trace_ok :
    x86LoadStoreFence.denote x86Config x86_addrSize_pos (traceStep false false) addressEnv [] =
      some (.unit, expectedTrace) := rfl

example : Tm.Eval (instrMem x86Config x86_addrSize_pos (traceStep false false))
    addressEnv (x86LoadStoreFence.toLambdaSSA x86Config) [] .unit expectedTrace :=
  (x86LoadStoreFence_eval_iff ..).mpr trace_ok

example : Region.Eval (instrMem x86Config x86_addrSize_pos (traceStep false false))
    addressEnv (x86LoadStoreFence.toRegion x86Config) [] 0 .unit expectedTrace :=
  (x86LoadStoreFence_region_eval_iff ..).mpr ⟨rfl, trace_ok⟩

example : x86LoadStoreFence.denote x86Config x86_addrSize_pos
    (traceStep true false) addressEnv [] = none := rfl

example (v : Value Atom) (log : Trace) :
    ¬ Tm.Eval (instrMem x86Config x86_addrSize_pos (traceStep false true))
      addressEnv (x86LoadStoreFence.toLambdaSSA x86Config) [] v log := by
  rw [x86LoadStoreFence_eval_iff]
  change none ≠ some (v, log)
  simp

/-- A byte cannot serve as a 64-bit address. -/
example : x86LoadStoreFence.denote x86Config x86_addrSize_pos (traceStep false false)
    (fun _ => .atom ⟨w8, 42#8⟩) [] = none := rfl

end Silmaril.Machine.MemInterface.V2.Sail

end
