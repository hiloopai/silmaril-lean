module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Model
public import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Thms

/-! # Executing the provider on its captured memory -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {n base addr : Nat} {mi : MemInst} {d : State} {x : LocalIdx} {i v : Cell}

private theorem compare_steps (hn : valid n) (hx : f.local? x = some (some (.i32 i))) :
    Steps P host
      ⟨s, f, expression [.localGet x, .intConst .i32 (BitVec.ofNat 32 n), .intRelOp .i32 (.lt .unsigned)]⟩
      ⟨s, f, [constI32 (if i.toNat < n then 1 else 0)]⟩ := by
  have he : intRelOp .i32 (.lt .unsigned) i (BitVec.ofNat 32 n) = (if i.toNat < n then 1 else 0) := by
    simp only [intRelOp, bool32, decide_eq_true_eq]
    exact congrArg (fun m : Nat => if i.toNat < m then (1 : Cell) else 0) (Memory.capacity_toNat hn)
  rw [← he]
  exact ((Step.variable (.localGet hx)).steps.ctxtInstrs (vs := [])
    (rest := [constI32 (BitVec.ofNat 32 n), .plain (.intRelOp .i32 (.lt .unsigned))])).tail
      (.numeric .intRelOp)

private theorem guard_steps (hn : valid n) (hx : f.local? x = some (some (.i32 i))) :
    Steps P host
      ⟨s, f, expression [.localGet x, .intConst .i32 (BitVec.ofNat 32 n),
        .intRelOp .i32 (.lt .unsigned), .if_ .empty [] [.unreachable]]⟩
      ⟨s, f, if i.toNat < n then [] else [.trap]⟩ := by
  have start := (compare_steps (P := P) (host := host) (s := s) hn hx).ctxtInstrs
    (vs := []) (rest := [.plain (.if_ .empty [] [.unreachable])])
  have block (es : Expr) : Step P host ⟨s, f, [.plain (.block .empty es)]⟩
      ⟨s, f, [.label 0 [] (expression es)]⟩ :=
    .block (vs := []) (t₁ := []) (t₂ := []) rfl rfl
  by_cases hi : i.toNat < n
  · rw [ite_eq_left hi] at start ⊢
    exact ((start.tail (.ifTrue (by decide : (1 : Cell) ≠ 0))).tail (block [])).tail
      (.labelVals (vs := []))
  · rw [ite_eq_right hi] at start ⊢
    exact ((((start.tail .ifFalse).tail (block _)).tail (.ctxtLabel (.parametric .unreachable))).tail
      .trapLabel)

private theorem address_steps (hn : valid n) (hx : f.local? x = some (some (.i32 i)))
    (rest : List Admin) :
    Steps P host ⟨s, f, expression (addressCode n x) ++ rest⟩
      ⟨s, f, if i.toNat < n then constI32 (i * 4) :: rest else [.trap]⟩ := by
  let suffix : List Admin := [.plain (.localGet x), constI32 4, .plain (.intBinOp .i32 .mul)]
  have start := (guard_steps (P := P) (host := host) (s := s) hn hx).ctxtInstrs
    (vs := []) (rest := suffix ++ rest)
  by_cases hi : i.toNat < n
  · rw [ite_eq_left hi] at start ⊢
    have mul : Steps P host ⟨s, f, suffix⟩ ⟨s, f, [constI32 (i * 4)]⟩ :=
      ((Step.variable (.localGet hx)).steps.ctxtInstrs (vs := [])
        (rest := [constI32 4, .plain (.intBinOp .i32 .mul)])).tail (.numeric (.intBinOp rfl))
    exact start.trans (mul.ctxtInstrs (vs := []) (rest := rest))
  · rw [ite_eq_right hi] at start ⊢
    exact start.tail (.trapInstrs (vs := []) (rest := suffix ++ rest) (.inr (by simp [suffix])))

private theorem load_step (hm : s.mem? f ⟨0⟩ = some (addr, mi))
    (hr : Memory.Rep n mi d) (hi : i.toNat < n) :
    Step P host ⟨s, f, [constI32 (i * 4), .plain (.intLoad .i32 none ⟨0⟩ ⟨2, 0⟩)]⟩
      ⟨s, f, [constI32 (d i)]⟩ := by
  have hl := hr.load hi
  rw [← Memory.addr_toNat hr.valid hi] at hl
  have h := MemoryStep.loadIntVal (P := P) (a := .i32) (t := .i32) (arg := ⟨2, 0⟩)
    (i := i * 4#32) (c := d i) hm hl
  exact .memory h

private theorem store_step (hm : s.mem? f ⟨0⟩ = some (addr, mi)) (hn : valid n) (hi : i.toNat < n)
    {bs : ByteArray} (hw : Execution.Memory.store mi.bytes (i.toNat * 4) (count := 4) v = some bs) :
    Step P host ⟨s, f, [constI32 (i * 4), constI32 v, .plain (.intStore .i32 none ⟨0⟩ ⟨2, 0⟩)]⟩
      ⟨s.setMem addr {mi with bytes := bs}, f, []⟩ := by
  rw [← Memory.addr_toNat hn hi] at hw
  exact .memory (.storeIntVal (a := .i32) (t := .i32) (arg := ⟨2, 0⟩) (i := i * 4#32) (c := v) hm hw)

theorem body_steps (live : Live n base addr s d) (q : Call) :
    let f := Frame.forCall (modInst base addr) (q.args.map Val.i32) []
    Steps P host ⟨s, f, expression (q.word.body n)⟩
      ⟨post n addr s q, f, (result (step n d q).2).toAdmin⟩ := by
  obtain ⟨mi, hm, hr⟩ := live.memory
  let f := Frame.forCall (modInst base addr) (q.args.map Val.i32) []
  have lookup : s.mem? f ⟨0⟩ = some (addr, mi) := by
    change (do return (addr, ← s.mems[addr]?)) = some (addr, mi)
    rw [hm]
    rfl
  cases q with
  | fetch i =>
    have start := address_steps (P := P) (host := host) (s := s) (f := f)
      (x := ⟨0⟩) (i := i) hr.valid rfl [.plain (.intLoad .i32 none ⟨0⟩ ⟨2, 0⟩)]
    by_cases hi : i.toNat < n
    · rw [ite_eq_left hi] at start
      simp only [step, ite_eq_left hi]
      exact start.tail (load_step lookup hr hi)
    · rw [ite_eq_right hi] at start
      simp only [step, ite_eq_right hi]
      exact start
  | store v i =>
    let store32 : Admin := .plain (.intStore .i32 none ⟨0⟩ ⟨2, 0⟩)
    have start := address_steps (P := P) (host := host) (s := s) (f := f)
      (x := ⟨1⟩) (i := i) hr.valid rfl [.plain (.localGet ⟨0⟩), store32]
    by_cases hi : i.toNat < n
    · obtain ⟨bs, hw, _⟩ := hr.store hi v
      rw [ite_eq_left hi] at start
      simp only [step, post, ite_eq_left hi, hm, hw]
      have get : Step P host ⟨s, f, [.plain (.localGet ⟨0⟩)]⟩ ⟨s, f, [constI32 v]⟩ :=
        .variable (.localGet rfl)
      exact (start.trans (get.steps.ctxtInstrs (vs := [.i32 (i * 4)]) (rest := [store32]))).tail
        (store_step lookup hr.valid hi hw)
    · rw [ite_eq_right hi] at start
      simp only [step, post, ite_eq_right hi]
      exact start

end Silmaril.Wasm.Execution.ForthEngine.Device.Proofs
