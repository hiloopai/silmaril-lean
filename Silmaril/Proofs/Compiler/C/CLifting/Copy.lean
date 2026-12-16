module

public import Silmaril.Compiler.C.CLifting.Copy
import Silmaril.Compiler.C.Sem.C2Activation.Defs
import Silmaril.Compiler.C.Sem.C1LirScalarEncoding.Defs
import Silmaril.SSA.SimpleProfiles.Thms
import Silmaril.Proofs.Compiler.C.CLifting.Leaves

public section
namespace Silmaril.Proofs.Compiler.C.CLifting

open Silmaril.Cerberus Silmaril.Cerberus.Ail Silmaril.Compile.C Silmaril.Compile.C.Sem
open Silmaril.Compiler.C.CLifting Silmaril.SSA.SimpleProfiles

variable {P : C2.Prog} {g : Sym} (c : Copy P g)

private theorem signed64 (v : BitVec 64) : C1.convTo (.int 8 true) v.toInt = .ok v.toInt := by
  have fits : C1.inRange 8 true v.toInt = true := by
    change (decide (-9223372036854775808 ≤ v.toInt) && decide (v.toInt < 9223372036854775808)) = true
    have := v.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
    split <;> omega
  simp [C1.convTo, C1.wrap, fits]

private theorem decode (n : Nat) : C1.wrap 8 true n = (BitVec.ofNat 64 n).toInt := by
  rw [C1.wrap_eq _ _ _ (by decide)]
  simp only [C0.wrap, Bool.true_and, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  split <;> split <;> omega

private theorem encode (v : BitVec 64) :
    C1.Memory.le 8 v.toInt = (Silmaril.KBytes.unpack 8 v.toNat).toArray := by
  have bits : (C1.wrap 8 false v.toInt).toNat = v.toNat := by
    have := v.isLt
    rw [C1.wrap_eq _ _ _ (by decide)]
    simp only [C0.wrap, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BitVec.toInt_eq_toNat_cond]
    split <;> omega
  have byte (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
    apply UInt8.toNat_inj.mp
    simp
  simp [C1.Memory.le, bits, List.range'_succ, Silmaril.KBytes.unpack, byte]

private def args (env : C1.Env) (p out : BitVec 64) : C1.Env :=
  (active env c.x p).setReg c.y.number out.toNat

private theorem initLocal (k : Nat) (env : C1.Env) (p out : BitVec 64)
    (s : TypedStatement) (next : C0.Kont) (hs : s.node = .declaration [(c.z, some c.init)]) :
    C2.step P (k+4) c.fd (some s) next (args c env p out) =
      .ok (.running none next, (args c env p out).setReg c.z.number p.toNat) := by
  let a := args c env p out
  obtain ⟨q, ty, e, u, cast, arg, result⟩ := c.cast
  have found : a.regs[c.x.number]? = some (p.toNat : Int) := by
    simp only [a, args, C1.Env.setReg, active, Std.HashMap.getElem?_insert]
    simp [Ne.symm c.frame.xy]
  have init : C2.evalE P (k+3) c.fd c.init a = .ok (p.toNat, a) := by
    rw [C2.evalE, cast, result]
    simp only [readSlot arg k a p c.frame.xReg found, arg.ty, convPtr, Bind.bind, Except.bind,
      pure, Except.pure]
  have free : a.frame[c.z.number]? = none := by simp [a, args, C1.Env.setReg, active]
  have has := (Bool.and_eq_true _ _).mp c.frame.zReg
  change C2.step P (k+4) _ _ _ a = _
  simp only [C2.step, hs, List.forIn_cons, free, has.1, init, c.frame.zType, Bind.bind, Except.bind, Option.getD_some, convPtr]
  rfl

private theorem readSize (k : Nat) (a : C1.Env) (p v : BitVec 64)
    (found : a.regs[c.z.number]? = some (p.toNat : Int))
    (read : C1.load a.mem (.int 8 true) (p.toNat + 24) = .ok v.toInt) :
    C2.evalE P (k+6) c.fd c.rhs a = .ok (v.toInt, a) := by
  obtain ⟨q, t, r, l, base, point, name, leaf, cast, ty, rv, rt, lt, hm, field,
    bt, layout, _⟩ := c.read
  have address : C2.evalL P (k+4) c.fd l a = .ok (.mem (p.toNat+24), a) := by
    rw [C2.evalL, hm]
    simp only [slotMember field k a p c.frame.zReg found, C1.Place.addr, bt, layout,
      Nat.add_zero, Bind.bind, Except.bind, pure, Except.pure]
  have snap : C2.evalE P (k+5) c.fd r a = .ok (v.toInt, a) := by
    rw [C2.evalE, rv]
    simp only [address, C1.readPlace, lt, read, Bind.bind, Except.bind, pure, Except.pure]
  rw [C2.evalE, cast, ty]
  simp only [snap, rt, signed64, Bind.bind, Except.bind, pure, Except.pure]

private theorem assignSize (k : Nat) (a : C1.Env) (p out v : BitVec 64)
    (e : TypedExpression) (assign : e.node = .assign c.lhs c.rhs) (ty : typeOf e = .int 8 true)
    (z : a.regs[c.z.number]? = some (p.toNat : Int))
    (y : a.regs[c.y.number]? = some (out.toNat : Int))
    (read : C1.load a.mem (.int 8 true) (p.toNat + 24) = .ok v.toInt)
    (store : C1.store a.mem (.int 8 true) out.toNat v.toInt = .ok (copyResult a out v).mem) :
    C2.evalD P (k+8) c.fd e a = .ok (copyResult a out v) := by
  obtain ⟨ptr, deref, arg, lt⟩ := c.write
  have dst : C2.evalL P (k+6) c.fd c.lhs a = .ok (.mem out.toNat, a) := by
    rw [C2.evalL, deref]
    simp only [readSlot arg (k+3) a out c.frame.yReg y, Int.toNat_natCast, Bind.bind,
      Except.bind, pure, Except.pure]
  simp only [C2.evalD, ty, C2.aggOf]
  rw [C2.evalE, assign]
  simp only [readSize c k a p v z read, dst, lt, signed64, C1.writePlace, C1.Env.withMem,
    store, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem copyLoop (k : Nat) (env : C1.Env) (p out v : BitVec 64)
    (read : C1.load env.mem (.int 8 true) (p.toNat + 24) = .ok v.toInt)
    (write : C1.store env.mem (.int 8 true) out.toNat v.toInt = .ok (copyResult env out v).mem) :
    C2.loop P (k+14) c.fd (some c.fd.body) .stop (args c env p out) =
      .ok (some (.scalar 0), copyResult ((args c env p out).setReg c.z.number p.toNat) out v) := by
  obtain ⟨bs, s, t, u, e, z, block, decl, expr, assign, ty, ret, zero⟩ := c.block
  let a := (args c env p out).setReg c.z.number p.toNat
  have step := initLocal c (k+7) env p out s (.seq [t, u] .stop) decl
  have ev : C2.evalD P (k+8) c.fd e a = .ok (copyResult a out v) :=
    assignSize c k a p out v e assign ty (by simp [a, C1.Env.setReg])
      (by simp only [a, args, C1.Env.setReg, Std.HashMap.getElem?_insert]; simp [Ne.symm c.frame.yz])
      read write
  have last := evalLiteral (fd := c.fd) (P := P) zero (k+5) (copyResult a out v) (by rfl)
  unfold a at ev last
  have start : C2.loop P (k+14) c.fd (some c.fd.body) .stop (args c env p out) =
      C2.loop P (k+12) c.fd (some s) (.seq [t, u] .stop) (args c env p out) := by
    rw [C2.loop, C2.step, block]
    rfl
  rw [start, C2.loop, step]
  simp only [C2.loop, C2.step, expr, ret, c.ret, C2.aggOf,
    ev, last, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem copyCall (c : Copy P g) (k : Nat) (env : C1.Env) (p out v : BitVec 64)
    (read : C1.load env.mem (.int 8 true) (p.toNat + 24) = .ok v.toInt)
    (write : C1.store env.mem (.int 8 true) out.toNat v.toInt = .ok (copyResult env out v).mem) :
    C2.callFn P (k+15) g [.scalar p.toNat, .scalar out.toNat] env =
      .ok (.scalar 0, copyResult env out v) := by
  have init : C2.activation P c.fd [.scalar p.toNat, .scalar out.toNat] env =
      .ok (args c env p out) := by
    simp [C2.activation, c.frame.params, c.frame.locals, convPtr, args, active]
    rfl
  have run := C2.callFn_of_activation P (k+14) g c.fd _ env _ _ (some (.scalar 0)) 0
    c.lookup (by simp [c.frame.params]) init (copyLoop c k env p out v read write)
    (by simp [c.ret, C2.aggOf]) (by simp) (by rw [c.ret]; rfl)
  have sp : (copyResult env out v).mem.sp = env.mem.sp :=
    (C1LirScalarEncoding.writeOffsets_shape _ _ _ _).2.2.2
  change C2.callFn _ _ _ _ _ = .ok (.scalar 0,
    ⟨env.regs, env.frame, { (copyResult env out v).mem with sp := env.mem.sp }, env.out⟩) at run
  have restore (m : C1.Memory) (hs : m.sp = env.mem.sp) :
      { m with sp := env.mem.sp } = m := by rw [← hs]
  rw [restore _ sp] at run
  exact run

theorem copySound (c : Copy P g) (k : Nat) (env : C1.Env) (G : Grants)
    (h : Heap) (p out : BitVec 64) (ok : CopyReady env.mem G h p out) :
    let v := load h .i64 (p.toNat + 24)
    (memjrnlFileSize p out).runMem G h = some (0#32, store h .i64 out.toNat v) ∧
      C2.callFn P (k+15) g [.scalar p.toNat, .scalar out.toNat] env =
        .ok (.scalar 0, copyResult env out v) := by
  let v : BitVec 64 := load h .i64 (p.toNat + 24)
  constructor
  · rw [fileSize_run, ite_eq_left ⟨ok.read, ok.write⟩]
  · apply copyCall c k env p out v
    · simp only [C1.load, C1.width, ok.bytes, Bind.bind, Except.bind, pure, Except.pure,
        littleEndian, decode]
      rfl
    · simp only [C1.store, C1.width, encode, copyResult]
      exact C1LirScalarStore.writeBytes_actual _ _ _ ok.valid ok.writable

end Silmaril.Proofs.Compiler.C.CLifting
