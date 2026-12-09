module

public import ShortVeir.Path
public import ShortVeir.Memory
import all Veir.Dialects.Arith.OpInfo
import all Veir.Dialects.Cf.OpInfo
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Interpreter.RuntimeValue.Conforms
import all Veir.Data.LLVM.Int.Basic
import all Veir.Interpreter.Interp
import all Veir.IR.Attribute
import all Veir.IR.Basic
import all Veir.Data.Pointer.Basic
import all Veir.Interpreter.Memory
import all Veir.GlobalOpInfo

@[expose] public section
namespace ShortVeir
open Veir

def inputs (pc x : Nat) : Values :=
  #[word 64 pc, word 64 x, word 64 16, word 64 32, word 64 72,
    word 64 0, word 64 80, word 64 65536, word 64 65632]

def bv {w : Nat} (v : BitVec w) : RuntimeValue := .int w (.val v)
def f8 (b : Bool) := (BitVec.ofBool b).setWidth 8
def small (v : Nat) :=
  let x := BitVec.ofNat 64 v
  let cf := f8 (x.ult 127)
  let zf := f8 (x - 127 == 0)
  bv (BitVec.ofBool (f8 ((cf ||| zf) != 0) != 0))

theorem low (x : Nat) (h : x < 128) : small x = word 1 1 := by
  by_cases e : x = 127
  · subst x; rfl
  have h1 : (BitVec.ofNat 64 x).ult 127 = true := by
    simp [BitVec.ult, Nat.mod_eq_of_lt (show x < 2^64 by omega)]
    omega
  unfold small
  dsimp only
  rw [h1]
  cases (BitVec.ofNat 64 x - 127 == 0) <;> rfl

end ShortVeir
