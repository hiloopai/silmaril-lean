module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Body.Defs

@[expose] public section

/-! # Typing agreement for the scalar subprofile: the full elaborator's synthesis invariant

`Fragment.LowerScalar` proved lowering commutation for scalar expressions under the
hypothesis `TypedAs`: the full typed tree gives every node the expression's scalar type. This
module states what the production full elaborator (`Elab.elabAt`, #7937) maintains on that
subprofile, so that `TypedAs` becomes a theorem rather than a hypothesis.

* **Stores.** The elaborator's inference store is a union-find (`Elab.Store`: `make`, `find`,
  `merge`). `CellTy S c k` says cell `c` reads a value type of scalar `k`. `Frame S S'` says
  every settled cell keeps its type from `S` to `S'`. `fresh` cells and the merges that
  `typeBinOp` performs on equal scalar types are frames (`Thms`).
* **Scope.** `EnvOk Γ σ`: each local of `Γ` is bound in the elaborator's scope, initialized,
  with a cell settled at its scalar type.
* **Trees.** `Settled S Γ e τ`: the synthesis invariant, which implies `TypedAs` at store `S`.
* `binopStore` names the store after typing one binary operator.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- A cell holds a value type of scalar `k` (any alias). -/
def CellTy (S : Store) (c : Cell) (k : Scalar) : Prop := ∃ al, S.get c = .valtype ⟨k.full, al⟩

/-- Every settled cell keeps its value type (aliases may change). -/
def Frame (S S' : Store) : Prop :=
  ∀ x t, S.get x = .valtype t → ∃ al, S'.get x = .valtype ⟨t.typ, al⟩

/-- The full elaborator's scope agrees with `Γ`: each scalar local is bound, its cell is settled
at its scalar type, and it is initialized. -/
def EnvOk (Γ : ScalarLocals) (σ : State) : Prop :=
  ∀ x i k, Γ x = some (i, k) →
    ∃ li, σ.locals.lookup x = some li ∧ CellTy σ.store li.cell k ∧ li.cell ∉ σ.uninit

/-- A node carries one cell, settled at the expression's scalar type. -/
def NodeOk (S : Store) (Γ : ScalarLocals) (e : Wax.Instr) (τ : TypedInstr) : Prop :=
  ∀ c k, scalarCode Γ e = some (c, k) → ∃ cell, τ.info.cells = #[cell] ∧ CellTy S cell k

/-- **The synthesis invariant**: the typed tree has the expression's shape, carries no hints,
and every node's single cell is settled at its scalar type in store `S`. It implies `TypedAs`
(`Thms`), and unlike `TypedAs` it is preserved by `Frame`. -/
def Settled (S : Store) (Γ : ScalarLocals) : Wax.Instr → TypedInstr → Prop
  | e@(.get x), τ => τ.hints = {} ∧ (∃ l, τ.desc = .get ⟨x, l⟩) ∧ NodeOk S Γ e τ
  | e@(.binop o a b), τ =>
    τ.hints = {} ∧ (∃ l τa τb, τ.desc = .binOp ⟨embedBinop o, l⟩ τa τb ∧
      Settled S Γ a τa ∧ Settled S Γ b τb) ∧ NodeOk S Γ e τ
  | e@(.unop op a), τ =>
    τ.hints = {} ∧ (∃ l τa, τ.desc = .unOp ⟨embedUnop op, l⟩ τa ∧ Settled S Γ a τa) ∧
      NodeOk S Γ e τ
  | _, _ => False

/-- The store after typing a binary operator on two settled cells of one scalar type: the
operands' classes are merged unless the operator is `+ - * == !=`. -/
def binopStore (S : Store) (c1 c2 : Cell) (o : Wax.Binop) (k : Scalar) (al : Option String) : Store :=
  if o = .eq ∨ o = .ne ∨ o = .add ∨ o = .sub ∨ o = .mul then S
  else S.merge c1 c2 (.valtype ⟨k.full, al⟩)

end Silmaril.Wasm.Wax.Full.Fragment
