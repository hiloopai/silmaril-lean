module

public import Silmaril.Machine.MemInterface.V2.Sail.Defs
public import Silmaril.Machine.MemInterface.V2.X86.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Correctness

/-!
# V2 memory dialect: shallow/LambdaSSA agreement and x86 fixture

## Main theorem

`instrMem_iff` states that the inductive `instrMem` relation (LambdaSSA side)
and the total `MemOp.run` function (shallow side) agree exactly:

```
instrMem cfg hAddr step op arg s result s' ↔
MemOp.run cfg hAddr step op arg s = some (result, s')
```

**Abort convention**: when the oracle returns `Except.error abort`, `MemOp.run`
returns `none` and `instrMem` is `False`—no LambdaSSA execution exists.

## x86-64 fixture

Instantiated at `x86Config` from `V2.X86.Defs` (rems-project/sail-tiny-x86,
229bd84), which uses a 64-bit flat virtual address space and the standard x86
access descriptors and fence kinds.  Three Tiny-x86-style operations:
- **`x86_load_byte`** (`MOV r, [addr]`): single-byte data load.
- **`x86_store_byte`** (`MOV [addr], byte`): single-byte data write.
- **`x86_mfence`** (`MFENCE`): full memory fence.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail

open Silmaril.Isotope (Value)
open Silmaril.Sail.BitVec (Atom Width readWord w8 w32 w64)
open Silmaril.Machine.MemInterface.V2.X86

/-! ## Main correspondence theorem -/

/-- The LambdaSSA instruction relation and the shallow run function agree:
    `instrMem step op arg s result s'` holds if and only if
    `MemOp.run step op arg s = some (result, s')`.

    This is the central correctness statement for the memory dialect: every
    LambdaSSA-visible memory execution corresponds to exactly one successful
    oracle invocation, and vice versa. -/
theorem instrMem_iff (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (op : MemOp cfg) (arg : Value Atom) (s : σ)
    (result : Value Atom) (s' : σ) :
    instrMem cfg hAddr step op arg s result s' ↔
    MemOp.run cfg hAddr step op arg s = some (result, s') :=
  Proofs.Machine.MemInterface.V2.Sail.instrMem_iff cfg hAddr step op arg s result s'

/-! ## x86-64 configuration -/

/-- The x86-64 address size (64 bits) is positive. -/
theorem x86_addrSize_pos : 0 < x86Config.addrSize := by decide

/-! ## x86 single-byte load (`MOV r, [addr]`) -/

/-- The dialect primitive for a normal x86-64 single-byte data load. -/
def x86_load_byte : MemOp x86Config := .load readAcc ()

/-- `instrMem` for the x86 load holds when the oracle returns a successful read.
    The result is the first (only) byte from the read result `r`. -/
theorem x86_load_byte_ok {σ : Type} (step : MemStep x86Config σ)
    (addr : BitVec 64) (s : σ) (r : V2.ReadResult 1 0) (s' : σ)
    (hstep : step (.read 1 0 ⟨readAcc, addr, ()⟩) s = (.ok r, s')) :
    instrMem x86Config x86_addrSize_pos step x86_load_byte
      (.atom ⟨w64, addr⟩) s (.atom ⟨w8, u8ToBV (r.bytes ⟨0, by omega⟩)⟩) s' :=
  ⟨addr, r,
   -- readWord ⟨64, _⟩ (.atom ⟨w64, addr⟩) = some addr:
   -- w64 = ⟨64, by omega⟩ equals ⟨x86Config.addrSize, x86_addrSize_pos⟩ via
   -- Subtype.ext rfl (same .val = 64), and the transport is the identity.
   by simp only [readWord]; exact dif_pos (Subtype.ext rfl),
   hstep, rfl⟩

/-! ## x86 single-byte store (`MOV [addr], byte`) -/

/-- The dialect primitive for a normal x86-64 single-byte data write. -/
def x86_store_byte : MemOp x86Config := .store writeAcc ()

/-- `instrMem` for the x86 store holds when the oracle returns a successful write. -/
theorem x86_store_byte_ok {σ : Type} (step : MemStep x86Config σ)
    (addr : BitVec 64) (data : BitVec 8) (s : σ) (s' : σ)
    (hstep : step (.write 1 0 ⟨writeAcc, addr, ()⟩ (fun _ => bvToU8 data) Fin.elim0) s =
               (.ok (), s')) :
    instrMem x86Config x86_addrSize_pos step x86_store_byte
      (.pair (.atom ⟨w64, addr⟩) (.atom ⟨w8, data⟩)) s .unit s' :=
  ⟨rfl, .atom ⟨w64, addr⟩, .atom ⟨w8, data⟩, addr, data,
   rfl,
   by simp only [readWord]; exact dif_pos (Subtype.ext rfl),
   by simp only [readWord]; exact dif_pos (Subtype.ext rfl),
   hstep⟩

/-! ## x86 `MFENCE` -/

/-- The dialect primitive for x86-64 `MFENCE`. -/
def x86_mfence : MemOp x86Config := .fence .mfence

/-- `MFENCE` always advances the oracle state; no abort is possible. -/
theorem x86_mfence_ok {σ : Type} (step : MemStep x86Config σ) (s : σ) :
    instrMem x86Config x86_addrSize_pos step x86_mfence
      .unit s .unit (step (.barrier .mfence) s).2 :=
  ⟨rfl, rfl, rfl⟩

end Silmaril.Machine.MemInterface.V2.Sail
