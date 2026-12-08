module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs
public import Silmaril.Wasm.Binary.Core.Types

@[expose] public section

/-! # A structured instruction fragment for the writer's Core grammar theorem

`Frag.instr` and `Frag.list` pick out the instructions for which `CoreGrammar.Thms` proves that the
Wax writer's bytes are in the Core binary grammar at the instruction's bridge projection:
* local and global variable access;
* `br`, `br_if`, `call` and `return_call`;
* `br_table`, when its label vector's length fits the writer's `u32`;
* memory 0 loads and stores (plain and narrow) with an offset below `2 ^ 32`, and memory 0
  `memory.size`/`memory.grow`;
* untyped `select`, and the conversions `i32.wrap_i64`, `i64.extend_i32_s/u`,
  `f32.demote_f64` and `f64.promote_f32`;
* `nop`, `unreachable`, `drop` and `return`;
* constants (`i32.const`, `i64.const`, `f32.const`, `f64.const`), at every bit pattern;
* every numeric binary operator, and every unary operator the writer has an opcode for;
* `block`, `loop` and `if` with no block type or a numeric value type, nested arbitrarily.

The predicate is syntactic and decidable. Index bounds are not part of it: they come from the
bridge projection's success. -/

namespace Silmaril.Wasm.Wax.Full.Binary.CoreGrammar

open Silmaril.Wasm.Wax.Full.Target

/-- A numeric value type. -/
def Frag.valType : BValType → Bool
  | .i32 | .i64 | .f32 | .f64 => true
  | _ => false

/-- No block type, or a numeric value type. -/
def Frag.blockType : Option (Target.BlockType Spelling.binary) → Bool
  | none => true
  | some (.valType v) => Frag.valType v
  | some (.typeUse _) => false

mutual

/-- An instruction of the fragment. -/
def Frag.instr : BInstr → Bool
  | .block _ bt b => Frag.blockType bt && Frag.list b
  | .loop _ bt b => Frag.blockType bt && Frag.list b
  | .if _ bt t e => Frag.blockType bt && Frag.list t && Frag.list e
  | .localGet _ | .localSet _ | .localTee _ | .globalGet _ | .globalSet _ => true
  | .br _ | .brIf _ | .call _ | .returnCall _ => true
  | .select none => true
  | .load mem m _ | .store mem m _ | .loadS mem m _ _ _ | .storeS mem m _ _ =>
      mem == 0 && decide (m.offset < 2 ^ 32)
  | .memorySize x | .memoryGrow x => x == 0
  | .brTable ls _ => decide (ls.length < 2 ^ 32)
  | .i32WrapI64 | .i64ExtendI32 _ | .f32DemoteF64 | .f64PromoteF32 => true
  | .nop | .unreachable | .drop | .return => true
  | .const _ => true
  | .binOp _ => true
  | .unOp op => (unOpCode op).isSome
  | _ => false

/-- A sequence of fragment instructions. -/
def Frag.list : List BInstr → Bool
  | [] => true
  | i :: is => Frag.instr i && Frag.list is

end

/-- The encoding forms with the multi-memory and 64-bit-offset rules: `Memarg.memIdx`,
`Offset.u64` and `ReservedIdx.idx`. -/
def MemForms (F : Silmaril.Wasm.Binary.Core.Forms) : Prop :=
  F .memargMemIdx = true ∧ F .memargOffset64 = true ∧ F .memIdxImm = true

mutual

/-- `Frag`, widened to memory instructions at any memory index and any offset, for encoding
forms with the multi-memory and 64-bit-offset rules (`CoreGrammar.Thms`, `instrs_coreM`). -/
def FragM.instr : BInstr → Bool
  | .block _ bt b => Frag.blockType bt && FragM.list b
  | .loop _ bt b => Frag.blockType bt && FragM.list b
  | .if _ bt t e => Frag.blockType bt && FragM.list t && FragM.list e
  | .load _ _ _ | .store _ _ _ | .loadS _ _ _ _ _ | .storeS _ _ _ _ => true
  | .memorySize _ | .memoryGrow _ => true
  | i => Frag.instr i

/-- A sequence of `FragM` instructions. -/
def FragM.list : List BInstr → Bool
  | [] => true
  | i :: is => FragM.instr i && FragM.list is

end

end Silmaril.Wasm.Wax.Full.Binary.CoreGrammar
