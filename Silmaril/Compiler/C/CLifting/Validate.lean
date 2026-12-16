module

public import Silmaril.Compiler.C.CLifting.Thms

/-! # Per-input C2 rewrites

Return the shared SSA tree with a proof valid at every sufficient fuel.
The certificate for each pinned body is static. Dynamic checks inspect
grants and memory, without executing the C function. -/

@[expose] public section
namespace Silmaril.Compiler.C.CLifting

open Compile.C.Sem SSA.SimpleProfiles
open SSA.SQLite.CallsABI.Nominal (Val)

/-- Guard the array indexing in C1 even for a malformed input memory. -/
def Backed (m : C1.Memory) : Prop :=
  m.sp ≤ C1.base + m.bytes.size ∧ m.sp ≤ C1.base + m.init.size
  deriving Decidable

local instance readEq (m : C1.Memory) (a n : Nat) (bs : Array UInt8) :
    Decidable (m.readBytes a n = .ok bs) :=
  decidable_of_iff ((m.readBytes a n).toOption = some bs) (by cases m.readBytes a n <;> simp [Except.toOption])

instance (m : C1.Memory) (G : Grants) (h : Heap) (p : BitVec 64) (off : Nat) :
    Decidable (SameField m G h p off) := by unfold SameField; infer_instance

/-- A null input never requires any bytes. -/
def length? (env : C1.Env) (G : Grants) (h : Heap) (arg : Val (.ptr "sqlite3_str")) :
    let p : BitVec 64 := arg.bits
    Option {tree : Tree memory (BitVec 32) // ∀ k, ∃ r : BitVec 32,
      tree.runMem G h = some (r, h) ∧
      C2.callFn lengthProg (k+10) lengthSym [.scalar p.toNat] env = .ok (.scalar r.toInt, env)} :=
  let p : BitVec 64 := arg.bits
  if p = 0#64 ∨ Backed env.mem then
    if agree : SameField env.mem G h p 24 then
      some ⟨lengthBody.tree (p, ()), fun k => lengthCall k env G h p agree⟩
    else none
  else none

/-- Reads are checked against the initial heap, even on a self-copy. -/
def size? (env : C1.Env) (G : Grants) (h : Heap)
    (arg : Val (.ptr "sqlite3_file")) (dst : Val (.ptr "sqlite_int64")) :
    let p : BitVec 64 := arg.bits
    let out : BitVec 64 := dst.bits
    let v := load h .i64 (p.toNat + 24)
    Option {tree : Tree memory (BitVec 32) // ∀ k,
      tree.runMem G h = some (0#32, store h .i64 out.toNat v) ∧
      C2.callFn sizeProg (k+15) sizeSym [.scalar p.toNat, .scalar out.toNat] env =
        .ok (.scalar 0, copyResult env out v)} :=
  let p : BitVec 64 := arg.bits
  let out : BitVec 64 := dst.bits
  if backed : Backed env.mem then
    if ok : Allowed G.reads .i64 p 24 ∧ Allowed G.writes .i64 out 0 ∧
        env.mem.readBytes (p.toNat + 24) 8 = .ok (bytes h (window .i64 p 24)).toArray ∧
        env.mem.valid out.toNat 8 = true ∧ env.mem.roTop ≤ out.toNat then
      some ⟨fileSizeBody.tree (p, out, ()), fun k => sizeCall k env G h p out
        ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2, backed.1, backed.2⟩⟩
    else none
  else none

theorem length?_isSome (env : C1.Env) (G : Grants) (h : Heap) (p : BitVec 64) :
    (length? env G h ⟨p⟩).isSome ↔ (p = 0#64 ∨ Backed env.mem) ∧ SameField env.mem G h p 24 := by
  simp only [length?]
  split <;> simp_all

theorem size?_isSome (env : C1.Env) (G : Grants) (h : Heap) (p out : BitVec 64) :
    (size? env G h ⟨p⟩ ⟨out⟩).isSome ↔ CopyReady env.mem G h p out := by
  simp only [size?]
  split <;> grind [Backed, CopyReady]

end Silmaril.Compiler.C.CLifting
