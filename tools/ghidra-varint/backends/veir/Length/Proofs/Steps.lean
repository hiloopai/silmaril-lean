module

public import Length.Fixture
public import Length.Proofs.Transfer
public import Sound
import all Veir.Dialects.Arith.OpInfo
import all Veir.Dialects.Cf.OpInfo
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Interpreter.RuntimeValue.Conforms
import all Veir.Data.LLVM.Int.Basic
import all Veir.Interpreter.Interp
import all Veir.IR.Attribute
import all Veir.GlobalOpInfo

namespace GhidraReplay.Length
open Veir
open Silmaril.Machine.Ghidra.Varint

@[expose] public def block (rows : List Row) (r : Regs) (m : MemoryState) :=
  play 0 (fun i => (encode r)[i]?) m rows

public theorem returns (r : Regs) (m : MemoryState) :
    block [ret] r m = some (m, .return (encode r)) := by rfl

public theorem one (r : Regs) (m : MemoryState) :
    block pc4 r m = some (m, .branch (encode {r with rax := 1}) (label 9)) := by rfl

public theorem pad (r : Regs) (m : MemoryState) (dest : BlockPtr) :
    block (padding dest) r m = some (m, .branch (encode r) dest) := by rfl

def word (w x : Nat) := RuntimeValue.int w (.val (BitVec.ofNat w x))
def upd (e : Nat → Option RuntimeValue) (i : Nat) (val : RuntimeValue) :=
  fun j => if j = 7 + i then some val else e j
def envR (r : Regs) := fun (i : Nat) => (encode r)[i]?

def bv {w} (x : BitVec w) := RuntimeValue.int w (.val x)
def f8 (b : Bool) := (BitVec.ofBool b).setWidth 8
def keep (mask : BitVec 8) (old : Nat) (b : Bool) :=
  (mask ^^^ 1) &&& (BitVec.ofNat 8 old) ||| mask &&& f8 b

def shifted (r : Regs) :=
  let x := BitVec.ofNat 64 r.rdi
  let y := x >>> 7#64
  let cf := keep 1 r.cf ((x >>> 6#64 &&& 1) != 0)
  let of_ := keep 0 r.of_ (x.slt 0)
  let sf := keep 1 r.sf (y.slt 0)
  let zf := keep 1 r.zf (y == 0)
  let pf := keep 1 r.pf (((y &&& 255).cpop.setWidth 8 &&& 1) == 0)
  #[bv y, word 64 r.rax, bv cf, bv of_, bv sf, bv pf, bv zf]

set_option maxRecDepth 8192 in
theorem shifting (r : Regs) (m : MemoryState) (d : BlockPtr) :
    block (shift d) r m = some (m, .branch (shifted r) d) := by rfl

def replaced (a : BitVec 64) :=
  let z := a.setWidth 32 + 1
  ((a &&& 18446744069414584320 ||| z.setWidth 64).setWidth 32).setWidth 64

def increased (r : Regs) :=
  let a := BitVec.ofNat 64 r.rax
  let y := a.setWidth 32
  let z := y + 1
  let cf := f8 (z.ult y)
  let of_ := f8 (((y ^^^ z) &&& (1 ^^^ z)).slt 0)
  let d := replaced a
  let x := d.setWidth 32
  let sf := f8 (x.slt 0)
  let zf := f8 (x == 0)
  let pf := f8 (((x &&& 255).cpop.setWidth 8 &&& 1) == 0)
  #[word 64 r.rdi, bv d, bv cf, bv of_, bv sf, bv pf, bv zf]

set_option maxRecDepth 8192 in
theorem increment (r : Regs) (m : MemoryState) :
    block pc16 r m = some (m, .branch (increased r) (label 19)) := by rfl

private theorem cond9 (r : Regs) (m : MemoryState) :
    block pc9 r m =
      some (m, .branch (encode r) (if BitVec.ofNat 8 r.zf != 0 then label 32 else label 11)) := by
  change play 2 (upd (upd (envR r) 0 (word 8 0)) 1
    (bv (BitVec.ofBool (BitVec.ofNat 8 r.zf != 0)))) m (pc9.drop 2) = _
  cases (BitVec.ofNat 8 r.zf != 0) <;> rfl

private theorem cond23 (r : Regs) (m : MemoryState) :
    block pc23 r m =
      some (m, .branch (encode r) (if (BitVec.ofNat 8 r.zf ^^^ 1) != 0 then label 16 else label 25)) := by
  let flag := (BitVec.ofNat 8 r.zf ^^^ 1)
  let e := upd (upd (upd (envR r) 0 (word 8 1)) 1 (bv flag)) 2 (word 8 0)
  change play 4 (upd e 3 (bv (BitVec.ofBool (flag != 0)))) m (pc23.drop 4) =
    some (m, .branch (encode r) (if flag != 0 then label 16 else label 25))
  cases (flag != 0) <;> rfl

public theorem test9 (r : Regs) (m : MemoryState) (h : r.zf < 256) :
    block pc9 r m = some (m, .branch (encode r) (label (if r.zf = 0 then 11 else 32))) := by
  rw [cond9]
  simp [BitVec.toNat_eq, Nat.mod_eq_of_lt h]
  split <;> rfl

public theorem test23 (r : Regs) (m : MemoryState) (h : r.zf < 256) :
    block pc23 r m = some (m, .branch (encode r) (label (if r.zf ^^^ 1 = 0 then 25 else 16))) := by
  rw [cond23]
  simp [BitVec.toNat_eq, Nat.mod_eq_of_lt h]
  split <;> rfl

end GhidraReplay.Length
