module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Typing.Defs

@[expose] public section

/-! # Statement sequencing keeps settled cells: definitions

`Fragment.LowerScalar.Typing` showed that the production elaborator types one scalar
expression into a `Settled` tree whose store frames the old one (`Frame`). This module states
what is needed to carry that through *later statements*: the production statement sequencer
`Elab.seqWith`, given statements that each keep the frame, keeps it as a whole.

* `Keeps Q m`: whenever `m` succeeds, its initial and final states are related by `Q`.
* `FrameKeep P`: the relation "if `P` held, it still holds, and the store is framed". `P` is a
  scope invariant such as `EnvOk Γ`.
* `ScalarStmt Γ j`: `j` is the embedding of a scalar expression (`scalarCode`) within the
  dispatcher's fuel.

**Scope.** Not every production statement keeps the frame: the GC lane's reference equality
merges a settled reference cell into `.null` (`Elab.refEq?`, `x == null`). `Frame` is therefore
a hypothesis on each statement (`seqWith_frame`), discharged here for scalar statements.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- Whenever `m` succeeds, its initial and final states are related by `Q`. -/
def Keeps {α : Type} (Q : State → State → Prop) (m : ElabM α) : Prop :=
  ∀ env σ a σ', m env σ = .ok (a, σ') → Q σ σ'

/-- Under the scope invariant `P`: `P` is kept and the store is framed. -/
def FrameKeep (P : State → Prop) (σ σ' : State) : Prop :=
  P σ → P σ' ∧ Frame σ.store σ'.store

/-- A statement of the scalar subprofile: the embedding of a scalar expression, within the
dispatcher's fuel. -/
def ScalarStmt (Γ : ScalarLocals) (j : Instr Loc) : Prop :=
  ∃ l e c k, j = embedInstr l e ∧ scalarCode Γ e = some (c, k) ∧ scalarDepth e < dispatchFuel

end Silmaril.Wasm.Wax.Full.Fragment
