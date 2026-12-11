module

public import ShortVeir.Execution
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Interp
import all Veir.IR.Attribute
import all Veir.Data.LLVM.Int.Basic
import all Veir.Dialects.LLVM.OpInfo
import all Veir.GlobalOpInfo
import all Veir.Interfaces.DataLayoutInterfaces
import all Veir.DataLayout.RISCV64

@[expose] public section

namespace ShortVeir
open Veir

def objects : Array MemoryObject := #[⟨0,0⟩, ⟨65536,80⟩, ⟨65632,80⟩]

def cell (v : Nat) : MemoryByte := ⟨v.toUInt8, 0⟩

def patch (m : MemoryState) (p : UInt64) (v : MemoryByte) : MemoryState :=
  {m with bytes := m.bytes.insert p v}

def paint (m : MemoryState) (p : UInt64) (n v : Nat) : MemoryState :=
  (List.range n).foldl (fun a i => patch a (p + i.toUInt64) (cell (v / 256^i))) m

def save (m : MemoryState) (p n v : Nat) : MemoryState :=
  paint (paint m (65536 + p.toUInt64) n v) (65632 + p.toUInt64) n (256^n - 1)

theorem access {m : MemoryState} (h : m.objects = objects) (p : UInt64) (sz : UInt64)
    (ok : objects.any (·.holds p sz.toNat)) : m.checkAccess ⟨p⟩ sz = .ok () := by
  simp [MemoryState.checkAccess, h, ok]

set_option maxRecDepth 8192
theorem read (m : MemoryState) (p : UInt64) (v : UInt8)
    (hp : (Data.Pointer.mk p) ≠ .null)
    (ok : m.checkAccess ⟨p⟩ 1 = .ok ()) (hv : m.byte p = ⟨v,0⟩) :
    m.llvmLoad ⟨p⟩ (intTy 8) = .ok (word 8 v.toNat) := by
  unfold MemoryState.llvmLoad
  rw [ite_eq_right hp]
  have mask : m.loadPoison ⟨p⟩ 1 = .ok ⟨#[0]⟩ := by
    rw [MemoryState.loadPoison, ok]
    change Interp.ok (ByteArray.mk #[(m.byte (p+0)).poison]) = _
    simp [hv]
  have val : m.load ⟨p⟩ 1 = .ok ⟨#[v]⟩ := by
    rw [MemoryState.load, ok]
    change Interp.ok (ByteArray.mk #[(m.byte (p+0)).value]) = _
    simp [hv]
  simp only [MemoryState.hasPoison, val, mask]
  rfl

theorem store_one (m : MemoryState) (p : UInt64) (v : Nat)
    (hp : (Data.Pointer.mk p) ≠ .null) (ok : m.checkAccess ⟨p⟩ 1 = .ok ()) :
    m.llvmStore ⟨p⟩ (word 8 v) = .ok (paint m p 1 v) := by
  unfold MemoryState.llvmStore
  rw [ite_eq_right hp]
  change m.storeBits ⟨p⟩ (BitVec.ofNat 8 v) 0 = _
  unfold MemoryState.storeBits MemoryState.store
  simp only [ByteArray.size, Array.size_ofFn]
  rw [show (8 / 8 : Nat).toUInt64 = 1 by rfl, ok]
  simp [paint, patch, cell, List.range_succ]
  rfl

theorem store_eight (m : MemoryState) (p : UInt64) (v : Nat) (hv : v < 2^64)
    (hp : (Data.Pointer.mk p) ≠ .null) (ok : m.checkAccess ⟨p⟩ 8 = .ok ()) :
    m.llvmStore ⟨p⟩ (word 64 v) = .ok (paint m p 8 v) := by
  unfold MemoryState.llvmStore
  rw [ite_eq_right hp]
  change m.storeBits ⟨p⟩ (BitVec.ofNat 64 v) 0 = _
  unfold MemoryState.storeBits MemoryState.store
  simp only [ByteArray.size, Array.size_ofFn]
  rw [show (64 / 8 : Nat).toUInt64 = 8 by rfl, ok]
  have digit (j : Nat) : UInt8.ofBitVec ((BitVec.ofNat 64 v).extractLsb' j 8) = (v / 2^j).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.mod_eq_of_lt hv, Nat.shiftRight_eq_div_pow]
  simp [digit, paint, patch, cell, List.range_succ, List.range'_succ, ByteArray.getElem_eq_getElem_data]

def addr (p : UInt64) : RuntimeValue := .addr (.val ⟨p⟩)

private theorem aligned (p : UInt64) : (Data.Pointer.mk p).checkAlignment 1 = .ok () := by
  simp [Data.Pointer.checkAlignment, Nat.mod_one]

theorem ld (m : MemoryState) (p : UInt64) (v : UInt8)
    (hp : (Data.Pointer.mk p) ≠ .null) (obj : m.objects = objects)
    (ok : objects.any (·.holds p 1)) (hv : m.byte p = ⟨v,0⟩) :
    interpretOp' (.llvm .load) loadProps #[intTy 8] #[addr p] #[] m =
      .ok (#[word 8 v.toNat], m, none) := by
  have ha : Llvm.accessAlignment .riscv64 loadProps.alignment (intTy 8).val = 1 := by
    change ((DataLayout.queryRISCV64 (.integerType (.signless 8))).map _).getD 1 = 1
    rw [DataLayout.queryRISCV64]
    rfl
  change ((Data.Pointer.mk p).checkAlignment (Llvm.accessAlignment .riscv64 loadProps.alignment (intTy 8).val) >>= fun _ =>
    m.llvmLoad ⟨p⟩ (intTy 8) >>= fun v => Interp.ok (#[v],m,(none : Option Action))) = _
  rw [ha, aligned, read m p v hp (access obj p 1 ok) hv]
  rfl

theorem st1 (m : MemoryState) (p : UInt64) (v : Nat)
    (hp : (Data.Pointer.mk p) ≠ .null) (obj : m.objects = objects)
    (ok : objects.any (·.holds p 1)) :
    interpretOp' (.llvm .store) storeProps #[] #[word 8 v, addr p] #[] m =
      .ok (#[], paint m p 1 v, none) := by
  change ((Data.Pointer.mk p).checkAlignment 1 >>= fun _ =>
    m.llvmStore ⟨p⟩ (word 8 v) >>= fun t => Interp.ok (#[], t, none)) = _
  rw [aligned, store_one m p v hp (access obj p 1 ok)]
  rfl

theorem st8 (m : MemoryState) (p : UInt64) (v : Nat)
    (hp : (Data.Pointer.mk p) ≠ .null) (obj : m.objects = objects)
    (ok : objects.any (·.holds p 8)) (hv : v < 2^64) :
    interpretOp' (.llvm .store) storeProps #[] #[word 64 v, addr p] #[] m =
      .ok (#[], paint m p 8 v, none) := by
  change ((Data.Pointer.mk p).checkAlignment 1 >>= fun _ =>
    m.llvmStore ⟨p⟩ (word 64 v) >>= fun t => Interp.ok (#[], t, none)) = _
  rw [aligned, store_eight m p v hv hp (access obj p 8 ok)]
  rfl

theorem allocation :
    (MemoryState.empty.alloc 80 >>= fun (m,p) => m.alloc 80 >>= fun (u,q) =>
      Interp.ok (u.objects, p.address, q.address)) = .ok (objects, 65536, 65632) := by rfl

end ShortVeir
