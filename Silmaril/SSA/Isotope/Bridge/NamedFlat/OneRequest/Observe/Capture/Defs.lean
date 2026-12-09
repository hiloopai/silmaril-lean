module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Defs

/-! # RTL polling tables whose exit value is a captured register

The capture register `x = 7` has type `unit + unit`. Only the entry reads
it, passing it as the first block's parameter (`br 0 x`). Every block does
`r1 := poll(())` and cases on `r1`. On `inl` it jumps to the next block with
its parameter. On `inr` it exits to label `9` *with its parameter*. So the
exit value is the captured value, and observations depend on the capture.

- `rtlA`: one block, `0 → 0`.
- `rtlB`: two blocks, `0 → 1 → 0`.

`flatA`, `flatB` are their elaborations (one capture), and `flatA'`,
`flatB'` the closed graphs entered at a fixed parameter.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.CaptureExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open ObserveExample (N)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- `r1 := poll(()); case r1 {r2 ⇒ br next r0} {r3 ⇒ br 9 r0}`. -/
def capBlock (next : Nat) : CFG.Block (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨N 0, .let1 (N 1) (.app .poll .unit)
    (.term (.case (.val (.var (N 1))) (N 2) (.br (N next) (.var (N 0))) (N 3) (.br (N 9) (.var (N 0)))))⟩

def rtlA : CFG (ULift.{1} Nat) (ULift.{1} Nat) PollOp := ⟨.term (.br (N 0) (.var (N 7))), [(N 0, capBlock 0)]⟩

def rtlB : CFG (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨.term (.br (N 0) (.var (N 7))), [(N 0, capBlock 1), (N 1, capBlock 0)]⟩

/-- Poll; on `inl` jump to `next` with the parameter, on `inr` exit with it. -/
def capFlat {blocks n : Nat} (next : Fin (blocks + 1)) : LambdaSSA.Flat PollOp (blocks + 1) (n + 1) :=
  .let₁ (.op .poll .unit) (.case (.bv 0) (.br next (.bv 2)) (.br (Fin.last blocks) (.bv 2)))

def flatA : LambdaSSA.FiniteCFG PollOp 1 1 1 := ⟨.br 0 (.bv 0), fun _ => capFlat 0⟩

def flatB : LambdaSSA.FiniteCFG PollOp 2 1 1 := ⟨.br 0 (.bv 0), fun j => capFlat ⟨(j.val + 1) % 2, by omega⟩⟩

/-- `flatA` entered at a fixed parameter. -/
def flatA' (t : LetCase.LocallyNameless.Tm Empty PollOp 0) : LambdaSSA.FiniteCFG PollOp 1 1 0 :=
  ⟨.br 0 t, fun _ => capFlat 0⟩

/-- `flatB` entered at a fixed parameter. -/
def flatB' (t : LetCase.LocallyNameless.Tm Empty PollOp 0) : LambdaSSA.FiniteCFG PollOp 2 1 0 :=
  ⟨.br 0 t, fun j => capFlat ⟨(j.val + 1) % 2, by omega⟩⟩

/-- A capture block is well typed for any parameter context and local target of type `unit + unit`. -/
def capBlockW {blocks n : Nat} {β : BoundCtx (Ty Unit) n} (R : Fin blocks → Ty Unit) (next : Fin (blocks + 1))
    (hn : SSA.FiniteSum.append R (fun _ : Fin 1 => UU) next = UU)
    (hl : SSA.FiniteSum.append R (fun _ : Fin 1 => UU) (Fin.last blocks) = UU) :
    Body PollOp (SSA.FiniteSum.append R (fun _ : Fin 1 => UU)) (β.snoc UU) (capFlat next) :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.br next ⟨.bv 2, castLD hn.symm .bv⟩) (Body.br (Fin.last blocks) ⟨.bv 2, castLD hl.symm .bv⟩))

abbrev rowA : Fin 1 → Ty Unit := fun _ => UU
abbrev rowB : Fin 2 → Ty Unit := fun _ => UU

theorem append_rowA (j : Fin 2) : SSA.FiniteSum.append rowA (fun _ : Fin 1 => UU) j = UU := by
  fin_cases j <;> rfl

theorem append_rowB (j : Fin 3) : SSA.FiniteSum.append rowB (fun _ : Fin 1 => UU) j = UU := by
  fin_cases j <;> rfl

/-- The capture context: one register of type `unit + unit`. -/
abbrev capCtx : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc UU

def flatAW : Witness flatA capCtx rowA (fun _ => UU) where
  entry := Body.br (0 : Fin 2) ⟨.bv 0, castLD (append_rowA 0).symm .bv⟩
  block _ := capBlockW rowA 0 (append_rowA _) (append_rowA _)

def flatBW : Witness flatB capCtx rowB (fun _ => UU) where
  entry := Body.br (0 : Fin 3) ⟨.bv 0, castLD (append_rowB 0).symm .bv⟩
  block _ := capBlockW rowB _ (append_rowB _) (append_rowB _)

def flatAW' {t : LetCase.LocallyNameless.Tm Empty PollOp 0}
    (dt : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil t UU) :
    Witness (flatA' t) BoundCtx.nil rowA (fun _ => UU) where
  entry := Body.br (0 : Fin 2) ⟨t, castLD (append_rowA 0).symm dt⟩
  block _ := capBlockW rowA 0 (append_rowA _) (append_rowA _)

def flatBW' {t : LetCase.LocallyNameless.Tm Empty PollOp 0}
    (dt : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil t UU) :
    Witness (flatB' t) BoundCtx.nil rowB (fun _ => UU) where
  entry := Body.br (0 : Fin 3) ⟨t, castLD (append_rowB 0).symm dt⟩
  block _ := capBlockW rowB _ (append_rowB _) (append_rowB _)

end Silmaril.Isotope.Bridge.NamedFlat.CaptureExample
