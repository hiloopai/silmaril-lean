module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Instr

@[expose] public section

/-! # Wax full lowering, T7: exact inverses on the shared domain

Each law states that projection and embedding are inverse partial functions: a target
value projects to a Core value exactly when that Core value embeds to it. Hence both are
injective, and their domains are each other's images. Proofs are in
`Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge`.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

/-- Instructions. -/
theorem toCoreInstr_eq_ok (t : Target.BInstr) (i : Wasm.Instr) :
    toCoreInstr t = .ok i ↔ toTargetInstr i = .ok t :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.toCoreInstr_eq_ok t i

/-- Instruction sequences (expressions, function bodies). -/
theorem toCoreInstrs_eq_ok (ts : List Target.BInstr) (is : List Wasm.Instr) :
    toCoreInstrs ts = .ok is ↔ toTargetInstrs is = .ok ts :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.toCoreInstrs_eq_ok ts is

/-- Value types: the embedding is total. -/
theorem toCoreVal_eq_ok {t : Target.BValType} {v : Wasm.ValType} :
    toCoreVal t = .ok v ↔ toTargetVal v = t :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.toCoreVal_eq_ok

/-- Heap types: the embedding is total. -/
theorem toCoreHeap_eq_ok {t : Target.HeapType Nat} {h : Wasm.HeapType} :
    toCoreHeap t = .ok h ↔ toTargetHeap h = t :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.toCoreHeap_eq_ok

/-- Recursion groups (type definitions). -/
theorem toCoreRec_eq_ok {t : Target.BRecType} {r : Wasm.RecType} :
    toCoreRec t = .ok r ↔ toTargetRec r = .ok t :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.toCoreRec_eq_ok

/-- Limits with their address type. -/
theorem toCoreLimits_eq_ok {l : Target.Limits} {a : Wasm.AddrType} {c : Wasm.Limits} :
    toCoreLimits l = .ok (a, c) ↔ toTargetLimits a c = l :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.toCoreLimits_eq_ok

/-- Memory arguments: alignment exponent against alignment in bytes. -/
theorem toCoreMemArg_eq_ok {m : Target.MemArg} {a : Wasm.MemArg} :
    toCoreMemArg m = .ok a ↔ toTargetMemArg a = .ok m :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.toCoreMemArg_eq_ok

/-- `v128` immediates: 16 little-endian bytes. -/
theorem toCoreV128_eq_ok {v : ByteArray} {b : BitVec 128} :
    toCoreV128 v = .ok b ↔ toTargetV128 b = v :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.toCoreV128_eq_ok

/-- The instruction embedding is injective. -/
theorem toTargetInstr_injective {i i' : Wasm.Instr} {t : Target.BInstr}
    (h : toTargetInstr i = .ok t) (h' : toTargetInstr i' = .ok t) : i = i' :=
  Except.ok.inj (((toCoreInstr_eq_ok t i).mpr h).symm.trans ((toCoreInstr_eq_ok t i').mpr h'))

end Silmaril.Wasm.Wax.Full.Bridge
