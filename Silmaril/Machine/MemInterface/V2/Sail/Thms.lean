module

public import Silmaril.Machine.MemInterface.V2.Sail.Defs
public import Silmaril.Machine.MemInterface.V2.X86.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Correctness

/-!
# V2 Sail memory dialect: lowering correctness and x86 fixture

This file re-exports the two embedding correctness theorems and shows them in
action on a concrete `MemBlock x86Config` that sequences a byte load, a byte
store, and an `mfence`.

## Scope note

The oracle `MemStep cfg σ` is a *flat, single-state, deterministic function*.
It models one coherent-view handler for the **single-byte fragment** of the V2
interface.  It does **not** model x86-TSO, relaxed memory, or store-buffer
reordering: an x86-TSO model requires a non-deterministic relation over visible
memory states, not a pure total function.  The theorems here are about lowering
faithfulness (the LambdaSSA term computes what the sequential block spec says),
not about x86 memory-order soundness.
-/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom readWord)
open Silmaril.Machine.MemInterface.V2.X86

/-! ## Re-exported correctness theorems -/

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

/-! ### A concrete load → store → mfence block

```
  %r0 = load readAcc () [%env[0]]      -- byte load from env index 0 (address)
  %r1 = store writeAcc () [%env[0], %r0]  -- byte roundtrip store to same address
  %r2 = fence mfence                   -- full fence
  yield %r2                            -- return the fence's unit result
```

De Bruijn indexing in the initial environment:
  `env[0]` = the address argument (a `Value.atom` carrying a 64-bit address).
After step 0 (`letLoad`): `extend env %r0` — `env'[0] = %r0`, `env'[1] = env[0]`.
After step 1 (`letStore`): `extend env' %r1` — `env''[0] = %r1`, `env''[1] = %r0`, `env''[2] = env[0]`.
After step 2 (`letFence`): `extend env'' %r2` — `env'''[0] = %r2 = .unit`.
Yield: return `env'''[0] = .unit`.
-/

/-- A concrete x86-64 `MemBlock` that loads a byte, stores it back, issues an
`mfence`, and returns `Value.unit`. -/
def x86LoadStoreFence : MemBlock x86Config :=
  .letLoad  readAcc  () 0 <|  -- addr at env[0] → byte at index 0
  .letStore writeAcc () 1 0 <|  -- store env[1](addr) ← env[0](byte)
  .letFence .mfence <|          -- mfence
  .yield 0                      -- return the .unit from the fence

/-! ### Fixture theorems -/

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

/-- As a region: the block exits at label 0. -/
theorem x86LoadStoreFence_region_eval_iff {σ : Type} (step : MemStep x86Config σ)
    (env : Env Atom) (s : σ) (label : Nat) (result : Value Atom) (s' : σ) :
    Region.Eval (instrMem x86Config x86_addrSize_pos step) env
      (x86LoadStoreFence.toRegion x86Config) s label result s' ↔
    label = 0 ∧
    x86LoadStoreFence.denote x86Config x86_addrSize_pos step env s =
      some (result, s') :=
  MemBlock.toRegion_eval_iff x86Config x86_addrSize_pos step env
    x86LoadStoreFence s label result s'

end Silmaril.Machine.MemInterface.V2.Sail

end
