module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocalSeqB.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLocalSeqB

/-! # Declared-local code in Wax's declarative validator

Reusable lemmas for straight-line function bodies that **read and write locals**, in
`DeclBot`'s `SeqB` (the declarative judgement with bottom types). Through
`CompleteTail.checkModule_ok_iff_bodyB` they become acceptance by the production validator.
They are model-independent, stated over a validator context `C`, value types and resolved code,
so any decompiler family (one or many functions, with or without calls) can reuse them.

**Sequencing.**
* `seqB_append`: code sequences compose.
* `seqB_instr`: one unstructured instruction typed by `InstrT`, on any stack prefix.

**Expression code** (`Pushes C v c`: from any initialization array and stack prefix, `c` pushes
one `v` and leaves the array). It is built from:
* `pushes_localGet`: `local.get` of a **defaultable** local, whatever the initialization array;
* `pushes_instr`: any instruction typed `[] → [v]` (constants, nullary calls);
* `pushes_op2`: two operands, then an instruction typed `[v, v] → [v]` (binary operators, calls).

**Writes and initialization.**
* `seqB_localSet`: `local.set` consumes a `v` and marks its local initialized.
* `seqB_writes`, `seqB_writes_then`: a list of writes, then an expression. The resulting
  initialization array is exactly `writesInit ι ws`.
* `bodyB_writes_then`: such code is a function body (`BodyB`) when the result is the function's
  single return type.
* `writesInit_size`, `writesInit_mono`, `writesInit_written`: the initialization array keeps its
  size, keeps initialized locals, and marks every written local that is in range.
* `seqB_localGet_init`: `local.get` of a local that is initialized, of any type.
  With `writesInit_written`, this covers non-defaultable locals read after a write.

**Function contexts.** `localsAt_replicate` and `localsAt_params_locals`: a function whose
parameters and declared locals all have type `v` has `LocalsAt C v (m + nl)`.

**Not here:** any decompiler family, calls' signatures (`pushes_op2`/`pushes_instr` take the
instruction's `InstrT`), structured instructions (`block`, `if`, `loop`), `local.tee`, and the
module-level checks (`checkTypes`, `checkDecls`).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate

/-- Code sequences compose. -/
theorem seqB_append {C : Ctx} {ι ι₁ ι₂ : Init} {l₁ l₂ : List Target.BInstr}
    {a b c : List Opd} (h₁ : SeqB C ι l₁ a b ι₁) (h₂ : SeqB C ι₁ l₂ b c ι₂) :
    SeqB C ι (l₁ ++ l₂) a c ι₂ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.seqB_append h₁ h₂

/-- One unstructured instruction typed by `InstrT`, on any stack prefix. -/
theorem seqB_instr {C : Ctx} {ι ι' : Init} {i : Target.BInstr} {a b : List Target.BValType}
    (h : InstrT C ι i a b ι') (hs : structured i = false) (pre : List Opd) :
    SeqB C ι [i] (pre ++ a.map .val) (pre ++ b.map .val) ι' :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.seqB_instr h hs pre

/-- `local.get` of a defaultable local pushes its type, whatever the initialization array. -/
theorem pushes_localGet {C : Ctx} {k : Nat} {v : Target.BValType}
    (h : C.locals[k]? = some v) (hd : defaultable v = true) : Pushes C v [.localGet k] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.pushes_localGet h hd

/-- An instruction typed `[] → [v]` in every initialization state. -/
theorem pushes_instr {C : Ctx} {i : Target.BInstr} {v : Target.BValType}
    (h : ∀ ι, InstrT C ι i [] [v] ι) (hs : structured i = false) : Pushes C v [i] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.pushes_instr h hs

/-- Two operands, then an instruction typed `[v, v] → [v]`. -/
theorem pushes_op2 {C : Ctx} {a b : List Target.BInstr} {i : Target.BInstr}
    {v : Target.BValType} (ha : Pushes C v a) (hb : Pushes C v b)
    (h : ∀ ι, InstrT C ι i [v, v] [v] ι) (hs : structured i = false) :
    Pushes C v (a ++ b ++ [i]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.pushes_op2 ha hb h hs

/-- `local.set` consumes a `v` and marks its local initialized. -/
theorem seqB_localSet {C : Ctx} {k : Nat} {v : Target.BValType}
    (h : C.locals[k]? = some v) (ι : Init) (pre : List Opd) :
    SeqB C ι [.localSet k] (pre ++ [.val v]) pre (ι.setIfInBounds k true) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.seqB_localSet h ι pre

/-- `local.get` of an initialized local, of any type. -/
theorem seqB_localGet_init {C : Ctx} {ι : Init} {k : Nat} {v : Target.BValType}
    (h : C.locals[k]? = some v) (hi : ι[k]? = some true) (pre : List Opd) :
    SeqB C ι [.localGet k] pre (pre ++ [.val v]) ι :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.seqB_localGet_init h hi pre

/-- **Writes**: each write's code pushes its local's type; the stack is unchanged and the
initialization array becomes `writesInit ι ws`. -/
theorem seqB_writes {C : Ctx} {ws : List (Nat × List Target.BInstr)}
    (hw : ∀ w ∈ ws, ∃ v, C.locals[w.1]? = some v ∧ Pushes C v w.2) (ι : Init)
    (pre : List Opd) : SeqB C ι (writesCode ws) pre pre (writesInit ι ws) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.seqB_writes hw ι pre

/-- **Writes, then an expression**: one `v` is pushed. -/
theorem seqB_writes_then {C : Ctx} {ws : List (Nat × List Target.BInstr)}
    {e : List Target.BInstr} {v : Target.BValType}
    (hw : ∀ w ∈ ws, ∃ u, C.locals[w.1]? = some u ∧ Pushes C u w.2) (he : Pushes C v e)
    (ι : Init) (pre : List Opd) :
    SeqB C ι (writesCode ws ++ e) pre (pre ++ [.val v]) (writesInit ι ws) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.seqB_writes_then hw he ι pre

/-- **A writes-then-value function body** is `BodyB` when the value is the single return type.
The hypotheses are about the body's context, whose only label is the return type. -/
theorem bodyB_writes_then {C : Ctx} {ws : List (Nat × List Target.BInstr)}
    {e : List Target.BInstr} {v : Target.BValType} (hr : C.returns = [v])
    (hw : ∀ w ∈ ws, ∃ u, C.locals[w.1]? = some u ∧
      Pushes { C with labels := [C.returns] } u w.2)
    (he : Pushes { C with labels := [C.returns] } v e) (n : Nat) :
    BodyB C n (writesCode ws ++ e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.bodyB_writes_then hr hw he n

/-- The writes keep the initialization array's size. -/
theorem writesInit_size (ι : Init) (ws : List (Nat × List Target.BInstr)) :
    (writesInit ι ws).size = ι.size :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.writesInit_size ι ws

/-- The writes keep initialized locals initialized. -/
theorem writesInit_mono {k : Nat} (ι : Init) (ws : List (Nat × List Target.BInstr))
    (h : ι[k]? = some true) : (writesInit ι ws)[k]? = some true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.writesInit_mono ι ws h

/-- Every written local that is in range is initialized afterwards. -/
theorem writesInit_written {k : Nat} (ι : Init) (ws : List (Nat × List Target.BInstr))
    (h : k ∈ ws.map Prod.fst) (hk : k < ι.size) : (writesInit ι ws)[k]? = some true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.writesInit_written ι ws h hk

/-- Locals that are `n` copies of `v`. -/
theorem localsAt_replicate {C : Ctx} {v : Target.BValType} {n : Nat}
    (h : C.locals = (List.replicate n v).toArray) : LocalsAt C v n :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.localsAt_replicate h

/-- `m` parameters and `nl` declared locals, all of type `v`. -/
theorem localsAt_params_locals {C : Ctx} {v : Target.BValType} {m nl : Nat}
    (h : C.locals = (List.replicate m v ++ List.replicate nl v).toArray) :
    LocalsAt C v (m + nl) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP.localsAt_params_locals h

end Silmaril.Wasm.Wax.Full.Decompile.Param
