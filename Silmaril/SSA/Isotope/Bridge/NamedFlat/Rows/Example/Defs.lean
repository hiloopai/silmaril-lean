module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Defs

/-! # RTL tables whose blocks read a capture

The capture register `x = 7` has type `unit + unit`. The entry jumps to
block `0` with `()`. Every block does `r1 := poll(())`. On `inl` it jumps to
the next block with `()`. On `inr` it exits to label `9` with `x`, so the
capture is read *inside the block*.

- `readRA`: one block; `readRB`: two, alternating.
- `readA`, `readB`: their capture-exposing elaborations. In a block row the
  parameter is slot `0` and the capture slot `1`, so under `r1` and the
  case binder the capture is `bv 3`.
- `readA' v`, `readB' v`: the closed graphs with the capture specialized to
  the value `v`, so each block exits with the constant `valTm v`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RowsExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open ObserveExample (N)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- `r1 := poll(()); case r1 {r2 ⇒ br next ()} {r3 ⇒ br 9 x}`, with `x = 7` captured. -/
def readBlock (next : Nat) : CFG.Block (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨N 0, .let1 (N 1) (.app .poll .unit)
    (.term (.case (.val (.var (N 1))) (N 2) (.br (N next) .unit) (N 3) (.br (N 9) (.var (N 7)))))⟩

def readRA : CFG (ULift.{1} Nat) (ULift.{1} Nat) PollOp := ⟨.term (.br (N 0) .unit), [(N 0, readBlock 0)]⟩

def readRB : CFG (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨.term (.br (N 0) .unit), [(N 0, readBlock 1), (N 1, readBlock 0)]⟩

/-- Poll; on `inl` jump to `next` with `()`, on `inr` exit with the capture (`bv 3`). -/
def readFlat {blocks : Nat} (next : Fin (blocks + 1)) : LambdaSSA.Flat PollOp (blocks + 1) 2 :=
  .let₁ (.op .poll .unit) (.case (.bv 0) (.br next .unit) (.br (Fin.last blocks) (.bv 3)))

def readA : LambdaSSA.FiniteCFG PollOp 1 1 1 := ⟨.br 0 .unit, fun _ => readFlat 0⟩

def readB : LambdaSSA.FiniteCFG PollOp 2 1 1 := ⟨.br 0 .unit, fun j => readFlat ⟨(j.val + 1) % 2, by omega⟩⟩

/-- The capture context. -/
abbrev readCtx : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc UU

abbrev rowRA : Fin 1 → Ty Unit := fun _ => Un
abbrev rowRB : Fin 2 → Ty Unit := fun _ => Un

/-- A block-read polling block is well typed for any local target of type `unit`. -/
def readBlockW {blocks : Nat} (R : Fin blocks → Ty Unit) (next : Fin (blocks + 1))
    (hn : SSA.FiniteSum.append R (fun _ : Fin 1 => UU) next = Un)
    (hl : SSA.FiniteSum.append R (fun _ : Fin 1 => UU) (Fin.last blocks) = UU) :
    Body PollOp (SSA.FiniteSum.append R (fun _ : Fin 1 => UU)) (readCtx.snoc Un) (readFlat next) :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.br next ⟨.unit, castLD hn.symm .unit⟩) (Body.br (Fin.last blocks) ⟨.bv 3, castLD hl.symm .bv⟩))

theorem append_rowRA_0 : SSA.FiniteSum.append rowRA (fun _ : Fin 1 => UU) 0 = Un := rfl
theorem append_rowRA_1 : SSA.FiniteSum.append rowRA (fun _ : Fin 1 => UU) (Fin.last 1) = UU := rfl
theorem append_rowRB (j : Fin 2) : SSA.FiniteSum.append rowRB (fun _ : Fin 1 => UU) (⟨j.val, by omega⟩ : Fin 3) = Un := by
  fin_cases j <;> rfl
theorem append_rowRB_last : SSA.FiniteSum.append rowRB (fun _ : Fin 1 => UU) (Fin.last 2) = UU := rfl

def readAW : Witness readA readCtx rowRA (fun _ => UU) where
  entry := Body.br (0 : Fin 2) ⟨.unit, castLD append_rowRA_0.symm .unit⟩
  block _ := readBlockW rowRA 0 append_rowRA_0 append_rowRA_1

def readBW : Witness readB readCtx rowRB (fun _ => UU) where
  entry := Body.br (0 : Fin 3) ⟨.unit, castLD (append_rowRB 0).symm .unit⟩
  block j := readBlockW rowRB _ (append_rowRB ⟨(j.val + 1) % 2, by omega⟩) append_rowRB_last

section Specialized

open LetCase.Structural.Finite.Stop.PureAtom (CVal)

/-- `readFlat` with the capture replaced by the closed value `v`. -/
def readFlatV {blocks : Nat} (v : CVal Unit PollOp UU) (next : Fin (blocks + 1)) :
    LambdaSSA.Flat PollOp (blocks + 1) 1 :=
  .let₁ (.op .poll .unit) (.case (.bv 0) (.br next .unit) (.br (Fin.last blocks) (valTm UU v)))

def readA' (v : CVal Unit PollOp UU) : LambdaSSA.FiniteCFG PollOp 1 1 0 := ⟨.br 0 .unit, fun _ => readFlatV v 0⟩

def readB' (v : CVal Unit PollOp UU) : LambdaSSA.FiniteCFG PollOp 2 1 0 :=
  ⟨.br 0 .unit, fun j => readFlatV v ⟨(j.val + 1) % 2, by omega⟩⟩

def readBlockWV {blocks : Nat} (R : Fin blocks → Ty Unit) (v : CVal Unit PollOp UU) (next : Fin (blocks + 1))
    (hn : SSA.FiniteSum.append R (fun _ : Fin 1 => UU) next = Un)
    (hl : SSA.FiniteSum.append R (fun _ : Fin 1 => UU) (Fin.last blocks) = UU) :
    Body PollOp (SSA.FiniteSum.append R (fun _ : Fin 1 => UU)) (BoundCtx.nil.snoc Un) (readFlatV v next) :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.br next ⟨.unit, castLD hn.symm .unit⟩)
      (Body.br (Fin.last blocks) ⟨valTm UU v, castLD hl.symm (valD UU (.coprod .unit .unit) v)⟩))

def readAW' (v : CVal Unit PollOp UU) : Witness (readA' v) BoundCtx.nil rowRA (fun _ => UU) where
  entry := Body.br (0 : Fin 2) ⟨.unit, castLD append_rowRA_0.symm .unit⟩
  block _ := readBlockWV rowRA v 0 append_rowRA_0 append_rowRA_1

def readBW' (v : CVal Unit PollOp UU) : Witness (readB' v) BoundCtx.nil rowRB (fun _ => UU) where
  entry := Body.br (0 : Fin 3) ⟨.unit, castLD (append_rowRB 0).symm .unit⟩
  block j := readBlockWV rowRB v _ (append_rowRB ⟨(j.val + 1) % 2, by omega⟩) append_rowRB_last

end Specialized

end Silmaril.Isotope.Bridge.NamedFlat.RowsExample
