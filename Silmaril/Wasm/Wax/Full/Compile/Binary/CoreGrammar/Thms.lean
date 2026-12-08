module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar

/-! # The Wax writer's bytes are in the Core binary grammar, for a structured fragment

For every instruction sequence `l` in the fragment `Frag.list` whose bridge projection succeeds
(`Bridge.toCoreInstrs l = .ok is`), the Wax writer emits some bytes `bs` from any state
(`Emits (Binary.instrs l) bs`), and those bytes are in the Core grammar at exactly `is`
(`Binary.Core.Instrs F bs is`), for every set of encoding forms `F`. The same holds for an
expression and its `end` (`expr_core`).

* **Fragment** (`Frag`):
  * `local.get/set/tee` and `global.get/set`;
  * `br`, `br_if`, `call` and `return_call`;
  * `br_table`, when its label vector's length fits the writer's `u32`;
  * memory 0 loads and stores, plain and narrow, with an offset below `2 ^ 32`, and memory 0
    `memory.size`/`memory.grow` (the multi-memory and 64-bit-offset forms need form flags);
  * untyped `select`, and the conversions `i32.wrap_i64`, `i64.extend_i32_s/u`,
    `f32.demote_f64` and `f64.promote_f32`;
  * constants `i32.const`, `i64.const`, `f32.const` and `f64.const`, at every bit pattern;
  * `nop`, `unreachable`, `drop` and `return`;
  * every numeric binary operator, and every unary operator the writer has an opcode for;
  * `block`, `loop` and `if`, with no block type or a numeric value type, nested arbitrarily.
    `if` is covered both with and without an else branch.
* **Premises.** There is no fuel premise. `Frag` has two encoding conditions: `br_table`'s
  label-vector length fits a `u32`, and a memory instruction uses memory 0 with an offset
  below `2 ^ 32`. Under them the theorem holds for every `Forms`. Index bounds come from the
  projection's success (`toCoreIdx`). The proof is structural recursion on the nested
  instruction lists.
* **Reuse.** The operator opcodes come from the bridge's merged stage-1 lemmas `binOp_encodes`
  and `unOp_encodes`, through `instrBytes_of_emits`. Integer constants use the certified
  encoder's `encS_sound`, through `sleb_eq_encS`. Float constants use the Core `fN` rule,
  through `littleEndian_le`: the writer's little-endian bytes read back as the bit pattern.

**Consequence.** Since what a writer emits is determined, a model's grammar obligation for its
body bytes reduces to `Frag.list` and the bridge projection of its body. This replaces per-model
grammar inductions such as `itBodyBytes_grammar` and `stBody_grammar`.

**Not covered by the universal theorems:** other memories and offsets of `2 ^ 32` or more,
which are covered under the extended forms by `instrs_coreM`/`expr_coreM` (below). **Not
covered at all:** bulk memory, typed `select`, `try_table`, references, SIMD, and type-index
block types.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Binary.CoreGrammar

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target

theorem Frag.list_append (l₁ l₂ : List BInstr) :
    Frag.list (l₁ ++ l₂) = (Frag.list l₁ && Frag.list l₂) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.frag_list_append l₁ l₂

/-- What an instruction emits from any state is what `instrBytes` returns. -/
theorem instrBytes_of_emits {i : BInstr} {b : List UInt8} (h : Decode.Emits (Binary.instr i) b) :
    Binary.instrBytes i = .ok b :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.instrBytes_of_emits h

/-- **An instruction of the fragment.** -/
theorem instr_core {F : Silmaril.Wasm.Binary.Core.Forms} {i : BInstr} (hf : Frag.instr i = true)
    {ci : Silmaril.Wasm.Instr} (h : Bridge.toCoreInstr i = .ok ci) :
    ∃ b, Decode.Emits (Binary.instr i) b ∧ Silmaril.Wasm.Binary.Core.Instr F b ci :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.instr_core i hf h

/-- **A sequence of fragment instructions.** -/
theorem instrs_core {F : Silmaril.Wasm.Binary.Core.Forms} {l : List BInstr}
    (hf : Frag.list l = true) {is : List Silmaril.Wasm.Instr} (h : Bridge.toCoreInstrs l = .ok is) :
    ∃ b, Decode.Emits (Binary.instrs l) b ∧ Silmaril.Wasm.Binary.Core.Instrs F b is :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.list_core l hf h

/-- **An expression of fragment instructions.** -/
theorem expr_core {F : Silmaril.Wasm.Binary.Core.Forms} {l : List BInstr}
    (hf : Frag.list l = true) {is : List Silmaril.Wasm.Instr} (h : Bridge.toCoreInstrs l = .ok is) :
    ∃ b, Decode.Emits (Binary.expr l) b ∧ Silmaril.Wasm.Binary.Core.Expr F b is :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.expr_core hf h

/-! ## Extended encoding forms

`FragM` widens `Frag` to memory instructions at any memory index and any offset the bridge
accepts (below `2 ^ 64`), and to `memory.size`/`memory.grow` at any index. The theorems below
hold for every `F` with the multi-memory and 64-bit-offset rules (`MemForms F`), for example
`Forms.all` (`memForms_all`). The universal theorems above are unchanged. -/

theorem memForms_all : MemForms Silmaril.Wasm.Binary.Core.Forms.all := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- **A `FragM` sequence, under the extended forms.** -/
theorem instrs_coreM {F : Silmaril.Wasm.Binary.Core.Forms} (hF : MemForms F) {l : List BInstr}
    (hf : FragM.list l = true) {is : List Silmaril.Wasm.Instr}
    (h : Bridge.toCoreInstrs l = .ok is) :
    ∃ b, Decode.Emits (Binary.instrs l) b ∧ Silmaril.Wasm.Binary.Core.Instrs F b is :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.list_coreM hF l hf h

/-- **A `FragM` expression, under the extended forms.** -/
theorem expr_coreM {F : Silmaril.Wasm.Binary.Core.Forms} (hF : MemForms F) {l : List BInstr}
    (hf : FragM.list l = true) {is : List Silmaril.Wasm.Instr}
    (h : Bridge.toCoreInstrs l = .ok is) :
    ∃ b, Decode.Emits (Binary.expr l) b ∧ Silmaril.Wasm.Binary.Core.Expr F b is :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.expr_coreM hF hf h

/-! ## Per-body obligations of writer frames

A writer frame around several bodies (`MultiFnFrame`) asks, per body, for:
* the writer's bytes (`Emits`);
* their Core grammar at the projection;
* hint-freeness and empty hint attachment;
* no data indices.

For bodies in `Frag` whose bridge projection succeeds, all four follow from the facts below,
with no family-specific proof. -/

/-- A `Frag` body has no `hinted` node, and empty hint attachment leaves it unchanged. -/
theorem Frag.hintFree {l : List Target.BInstr} (hf : Frag.list l = true) :
    Binary.hasHints l = false ∧ Target.attachHints [] l = .ok l :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.frag_hintFree hf

/-- The projection of a `Frag` body mentions no data index: `Frag` has no `memory.init`,
`data.drop` or array data instruction. -/
theorem Frag.dataIdxs {l : List Target.BInstr} (hf : Frag.list l = true)
    {is : List Silmaril.Wasm.Instr} (h : Bridge.toCoreInstrs l = .ok is) :
    Silmaril.Wasm.Binary.Core.Expr.dataIdxs is = [] :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.frag_dataIdxsList l hf h

/-- **The bodies of a writer frame.** For code entries whose bodies are in `Frag` and project,
there are byte strings that the writer emits for each body and that are in the Core expression
grammar at every projection of it. These are `MultiFnFrame`'s `he` and `hb` premises. -/
theorem frame_bodies {F : Silmaril.Wasm.Binary.Core.Forms} {codes : List Target.Code}
    (h : ∀ c ∈ codes, Frag.list c.body = true ∧ ∃ e, Bridge.toCoreInstrs c.body = .ok e) :
    ∃ bbs, List.Forall₂ (fun c bb => Decode.Emits (Binary.expr c.body) bb) codes bbs ∧
      List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
        Silmaril.Wasm.Binary.Core.Expr F bb e) codes bbs :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.frame_bodies h

end Silmaril.Wasm.Wax.Full.Binary.CoreGrammar
