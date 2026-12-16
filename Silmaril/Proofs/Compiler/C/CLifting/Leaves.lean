module

public import Silmaril.Compiler.C.CLifting.Defs
import Silmaril.Compiler.C.Sem.C2Activation.Defs
import Silmaril.Compiler.C.Sem.C2Rules.Defs

public section
namespace Silmaril.Proofs.Compiler.C.CLifting

open Silmaril.Cerberus Silmaril.Cerberus.Ail Silmaril.Compile.C Silmaril.Compile.C.Sem
open Silmaril.Compiler.C.CLifting Silmaril.SSA.SimpleProfiles

variable {P : C2.Prog} {g x : Sym} {fd : C1.FunDef} {e : TypedExpression} {t : Ctype}

theorem convPtr (t : Ctype) (p : BitVec 64) :
    C1.convTo (.ptr t) p.toNat = .ok p.toNat := by
  have bound := p.isLt
  have fits : C1.inRange 8 false p.toNat = true := by
    change (decide (0 ≤ (p.toNat : Int)) && decide ((p.toNat : Int) < 18446744073709551616)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp [C1.convTo, C1.wrap, fits]

theorem convSigned (v : BitVec 32) : C1.convTo (.int 4 true) v.toInt = .ok v.toInt := by
  have fits : C1.inRange 4 true v.toInt = true := by
    change (decide (-2147483648 ≤ v.toInt) && decide (v.toInt < 2147483648)) = true
    have := v.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
    split <;> omega
  simp [C1.convTo, C1.wrap, fits]

private theorem uintToInt (v : BitVec 32) :
    C1.convTo (.int 4 true) v.toNat = .ok v.toInt := by
  rw [C1.convTo, C1.wrap_eq _ _ _ (by decide)]
  have bound := v.isLt
  simp only [C0.wrap, Bool.true_and, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> congr 1 <;> omega

private theorem unsigned (n : Nat) :
    C1.wrap 4 false n = (BitVec.ofNat 32 n).toNat := by
  rw [C1.wrap_eq _ _ _ (by decide)]
  simp [C0.wrap]

theorem evalLiteral {i : Int} (h : Literal e i) (k : Nat) (env : C1.Env)
    (fits : C1.convTo (.int 4 true) i = .ok i) :
    C2.evalE P (k+1) fd e env = .ok (i, env) := by
  obtain ⟨b, node⟩ := h.node
  rw [C2.evalE, node, h.ty]
  simp only [Silmaril.Compile.Forks.Csem.C.intConstValue, fits, Bind.bind, Except.bind,
    pure, Except.pure]

private theorem returnLoop {k : Nat} {env : C1.Env} {value result : Int}
    (ret : Returns fd e) (eval : C2.evalE P k fd e env = .ok (value, env))
    (convert : C1.convTo (.int 4 true) value = .ok result) :
    C2.loop P (k+4) fd (some fd.body) .stop env = .ok (some (.scalar result), env) := by
  obtain ⟨s, block, stmt⟩ := ret.block
  simp only [C2.loop, C2.step, block, stmt, ret.ret, C2.aggOf, eval, convert,
    Bind.bind, Except.bind, pure, Except.pure]

theorem constant (c : Constant P g) (k : Nat) (env : C1.Env) :
    C2.callFn P (k+6) g [] env = .ok (.scalar c.lower.value.toInt, env) := by
  let a : C1.Env := ⟨∅, ∅, env.mem, env.out⟩
  have init : C2.activation P c.fd [] env = .ok a := by
    simp [C2.activation, c.locals, c.params, a]
    rfl
  have ret := returnLoop c.returns (evalLiteral (P := P) c.literal k a (convSigned c.bits))
    (convSigned c.bits)
  exact C2.callFn_of_activation P (k+5) g c.fd [] env a a _ _ c.lookup (by simp [c.params])
    init ret (by simp [c.returns.ret, C2.aggOf]) (by simp)
    (by simpa [c.returns.ret, C2.Val.int, Constant.lower, Tree.value] using convSigned c.bits)

theorem readSlot (h : PointerRead x t e) (k : Nat) (env : C1.Env) (p : BitVec 64)
    (reg : fd.locals.contains x.number && !fd.inMem.contains x.number)
    (found : env.regs[x.number]? = some (p.toNat : Int)) :
    C2.evalE P (k+2) fd e env = .ok (p.toNat, env) := by
  obtain ⟨l, hr, hi⟩ := h.node
  simp [C2.evalE, hr, C2.evalL, hi, reg, C1.readPlace, found, Bind.bind, Except.bind, pure, Except.pure]

theorem slotMember {off : Nat} {ty : Ctype} (h : Member P x t e off ty)
    (k : Nat) (env : C1.Env) (p : BitVec 64)
    (reg : fd.locals.contains x.number && !fd.inMem.contains x.number)
    (found : env.regs[x.number]? = some (p.toNat : Int)) :
    C2.evalL P (k+3) fd e env = .ok (.mem (p.toNat + off), env) := by
  obtain ⟨base, m, hm, hbase, layout⟩ := h.node
  rw [C2.evalL, hm]
  simp only [readSlot hbase k env p reg found, hbase.ty, layout, Bind.bind, Except.bind,
    pure, Except.pure, Int.toNat_natCast]

private theorem evalPointer (arg : PointerArg fd x t) (h : PointerRead x t e)
    (k : Nat) (env : C1.Env) (p : BitVec 64) :
    C2.evalE P (k+2) fd e (active env x p) = .ok (p.toNat, active env x p) :=
  readSlot h k _ p arg.register (by simp [active])

theorem memberPlace {off : Nat} {ty : Ctype} (arg : PointerArg fd x t)
    (field : Member P x t e off ty) (k : Nat) (env : C1.Env) (p : BitVec 64) :
    C2.evalL P (k+3) fd e (active env x p) = .ok (.mem (p.toNat + off), active env x p) :=
  slotMember field k _ p arg.register (by simp [active])

private theorem evalGetter (c : Getter P g) (k : Nat) (env : C1.Env) (p : BitVec 64)
    (v : BitVec 32) (null : p = 0#64 → v = 0#32)
    (read : p ≠ 0#64 → C1.load env.mem (.int 4 false) (p.toNat + c.offset) = .ok v.toNat) :
    C2.evalE P (k+5) c.fd c.e (active env c.x p) = .ok (v.toNat, active env c.x p) := by
  obtain ⟨test, yes, no, field, ty, node, ht, hy, hm, _, hf, hn⟩ := c.select
  rw [C2.evalE, node, c.ty]
  simp only [evalPointer c.arg ht, Bind.bind, Except.bind]
  by_cases hz : p = 0#64
  · subst p
    rw [null rfl]
    simp only [evalLiteral hn _ _ (by rfl)]
    rfl
  · have nz : p.toNat ≠ 0 := by
      intro eq; apply hz; apply BitVec.eq_of_toNat_eq; exact eq
    have ev : C2.evalE P (k+4) c.fd yes (active env c.x p) = .ok (v.toNat, active env c.x p) := by
      rw [C2.evalE, hy]
      simp only [memberPlace c.arg hm, Bind.bind, Except.bind, C1.readPlace, hf]
      simp only [active, read hz, pure, Except.pure]
    simp [nz, ev, C1.convTo, unsigned, pure, Except.pure]

theorem getter (c : Getter P g) (k : Nat) (env : C1.Env) (p : BitVec 64)
    (v : BitVec 32) (null : p = 0#64 → v = 0#32)
    (read : p ≠ 0#64 → C1.load env.mem (.int 4 false) (p.toNat + c.offset) = .ok v.toNat) :
    C2.callFn P (k+10) g [.scalar p.toNat] env = .ok (.scalar v.toInt, env) := by
  have init : C2.activation P c.fd [.scalar p.toNat] env = .ok (active env c.x p) := by
    simp [C2.activation, c.arg.locals, c.arg.params, convPtr, active]
    rfl
  have ret := returnLoop c.returns (evalGetter c k env p v null read) (uintToInt v)
  exact C2.callFn_of_activation P (k+9) g c.fd [.scalar p.toNat] env (active env c.x p) (active env c.x p) (some (.scalar v.toInt)) v.toInt c.lookup (by simp [c.arg.params])
    init ret (by simp [c.returns.ret, C2.aggOf]) (by simp)
    (by simpa [c.returns.ret, C2.Val.int] using convSigned v)

theorem littleEndian (bs : List UInt8) :
    C1.Memory.ofLE bs.toArray = Silmaril.KBytes.leVal bs := by
  simp only [C1.Memory.ofLE, List.foldr_toArray]
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.foldr_cons, Silmaril.KBytes.leVal, ih]; omega

theorem lowerGetter (c : Getter P g) (k : Nat) (env : C1.Env) (G : Grants)
    (h : Heap) (p : BitVec 64) (agree : SameField env.mem G h p c.offset) :
    ∃ r : BitVec 32, (c.lower p).runMem G h = some (r, h) ∧
      C2.callFn P (k+10) g [.scalar p.toNat] env = .ok (.scalar r.toInt, env) := by
  by_cases hz : p = 0#64
  · exact ⟨0#32, by simp [Getter.lower, hz, Tree.runMem],
      getter c k env p _ (fun _ => rfl) (fun hn => (hn hz).elim)⟩
  · obtain ⟨allowed, read⟩ := agree hz
    refine ⟨load h .i32 (p.toNat + c.offset), ?_, getter c k env p _ (fun he => (hz he).elim) ?_⟩
    · simp [Getter.lower, hz, readField, Tree.runMem, allowed]
    · intro _
      simp only [C1.load, C1.width, read, Bind.bind, Except.bind, pure, Except.pure,
        littleEndian, unsigned]
      rfl

end Silmaril.Proofs.Compiler.C.CLifting
