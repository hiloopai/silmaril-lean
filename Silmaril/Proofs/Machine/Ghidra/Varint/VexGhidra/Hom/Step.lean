module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Defs
public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
open Vex

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem node (x : Node) (h : x.valid) : Step regs x.vex x.codec := by
  obtain ⟨p,k,a⟩ := x
  obtain ⟨hk, hk', hp, ha⟩ := h
  change 0 < k at hk
  change k ≤ 15 at hk'
  change p + k < bitMod 64 at hp
  cases a <;> refine ⟨rfl, ?_⟩ <;> intro l g s
  all_goals
    dsimp [Action.arg] at ha
    simp +decide [Node.vex, Node.codec, execBlock, execStmts, evalExpr, evalExprList,
      Codec.Instr.step, Codec.executeOps, Codec.Scratch.read, Codec.Varnode.size,
      hk, hk', hp, ha, Nat.ne_of_gt hk, Nat.not_lt.mpr hk', Nat.not_le.mpr hp,
      show Codec.modulus 8 = bitMod 64 from rfl, bind, Except.bind, pure, Except.pure,
      Guest.read, lookupTemp, splitRetSuffix, matchRetSuffix] <;> try rfl
  case branch =>
    rw [show evalOp "Iop_CmpNE8" [(8,g.rax % 256),(8,0)] =
      .ok (1, if g.rax % 256 == 0 then 0 else 1) from rfl]
    by_cases hz : g.rax % 256 = 0 <;> simp [regs, hz, flow]
  case wideStore =>
    simp only [regs]
    cases Codec.store l s g.rdi 8 g.rax <;> rfl
  case store =>
    simp only [regs]
    cases Codec.store l s g.rdi 1 (g.rax % 256) <;> rfl
  case load =>
    simp only [regs, Codec.load, bind, Except.bind]
    cases Codec.region l s .load g.rdi 1 <;> try rfl
    cases s.bytes[g.rdi - s.base]?.join <;> try rfl
    rename_i tag byte
    simp +decide [evalOp, Guest.write, Codec.Scratch.write, Codec.Unary.eval,
      pure, Except.pure, flow, regs, Nat.mod_eq_of_lt byte.toNat_lt]
end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
