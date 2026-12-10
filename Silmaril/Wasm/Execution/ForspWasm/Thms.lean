module

public import Silmaril.Wasm.Execution.ForspWasm.Defs
public import Silmaril.Wasm.Execution.Core.Step
public import Silmaril.Calculi.Forsp.Thms
import Silmaril.Proofs.Wasm.Execution.ForspWasm.Simulation

/-! # Core reductions and runs of the compiled Forsp computation -/

public section
namespace Silmaril.Wasm.Execution.ForspWasm

open Silmaril.Calculi

variable {H : Type} {w : World H} {P : Numerics.Profile}

/-- Emitted code uniquely determines the original instruction sequence, even
without the initial stack types or the memory context. -/
theorem compile_roundtrip {address? : MemIdx → Option AddrType} {is : Expr}
    {ts us : List IntType} {os : List Obj} (h : compile? address? is ts = some (os, us)) :
    os.mapM instruction? = some is :=
  Proofs.compile_roundtrip h

/-- Compiling without any memories selects the pure fragment. Such a
compilation succeeds unchanged for every memory context. -/
theorem compile_pure (address? : MemIdx → Option AddrType) {is : Expr} {ts us : List IntType}
    {os : List Obj} (h : compile? (fun _ => none) is ts = some (os, us)) :
    compile? address? is ts = some (os, us) :=
  Proofs.compile_pure address? h

/-- Every accepted program reaches corresponding results in both machines.
The same Core result is reachable for every profile and host. Forsp takes
exactly `n` transitions and returns that result with any fuel at least `n`.
Both machines preserve the world. The installed environment is unchanged. -/
theorem compile_correct (base : Env) {is : Expr} {xs : List Word}
    {os : List Obj} {ts : List IntType}
    (h : compile? w.address? is (xs.map Word.type) = some (os, ts)) :
    let env := install os base
    ∃ (r : Outcome) (n : Nat), n ≤ 2 * is.length + 1 ∧
      (∀ zs, r = .ok zs → zs.map Word.type = ts) ∧
      (∀ P host, Core.Steps P host (source w xs is) (sourceResult w r)) ∧
      Forsp.Runs rules (Forsp.graph handler) n (target w env xs os) (targetResult w env r) ∧
      ∀ fuel ≥ n, Forsp.run rules handler fuel (target w env xs os) = targetResult w env r :=
  Proofs.compile_correct base h

/-- For the host-free deterministic profile, `execute?` characterizes
*all* reachable Core normal forms, including the store and frame. -/
theorem normal_form_iff (base : Env) {is : Expr} {xs : List Word}
    {os : List Obj} {ts : List IntType}
    (h : compile? w.address? is (xs.map Word.type) = some (os, ts))
    (oracle : Numerics.GrowKind → Nat → Nat → Nat → Bool) (c : Core.Config H) :
    let P := Numerics.Profile.deterministic oracle
    let host : Core.HostSemantics H := fun _ _ _ _ => False
    (Core.Steps P host (source w xs is) c ∧ ∀ d, ¬ Core.Step P host c d) ↔
      ∃ r, execute? w xs is base = some (targetResult w (install os base) r) ∧
        c = sourceResult w r :=
  Proofs.normal_form_iff base h oracle c

/-- The top operand `y` on Forsp's stack is the right operand in Core. -/
theorem binary_correct (env : Env) (tail : List Obj) (t : IntType) (op : IntBinOp)
    (x y : BitVec t.width) :
    let st : State H := ⟨env, .data ⟨t, y⟩ :: .data ⟨t, x⟩ :: tail, w⟩
    let r := binary t op x y
    handler (.bin t op) st = reply st tail t r ∧
      Core.NumericStep P [.plain (.intConst t x), .plain (.intConst t y), .plain (.intBinOp t op)]
        (redexResult t r) :=
  ⟨Proofs.handler_bin env tail t op x y, Proofs.binary_step t op x y⟩

/-- A load at any resolved memory, with its declared address width, produces
the same word or trap. This also covers unaligned effective addresses. -/
theorem load_correct {mem : MemIdx} {ma : Nat} {mi : Core.MemInst}
    (hm : w.store.mem? w.frame mem = some (ma, mi))
    (env : Env) (tail : List Obj) (t : IntType) (arg : MemArg)
    (i : BitVec mi.type.address.intType.width) :
    let st : State H := ⟨env, .data ⟨mi.type.address.intType, i⟩ :: tail, w⟩
    let r := load t mi.bytes i.toNat arg
    handler (.load t mem arg) st = reply st tail t r ∧
      Core.MemoryStep P
        ⟨w.store, w.frame, [Core.aconst mi.type.address i, .plain (.intLoad t none mem arg)]⟩
        ⟨w.store, w.frame, redexResult t r⟩ :=
  ⟨Proofs.handler_load hm env tail t arg i, Proofs.load_step hm t arg i⟩

/-- Bounds are checked before any address truncation. -/
theorem load_trap_iff (t : IntType) (bytes : ByteArray) (i : Nat) (arg : MemArg) :
    load t bytes i arg = .error .outOfBounds ↔ bytes.size < i + arg.offset.val + t.width / 8 := by
  unfold load Memory.load Memory.readBytes Core.effAddr
  split <;> simp_all

end Silmaril.Wasm.Execution.ForspWasm
