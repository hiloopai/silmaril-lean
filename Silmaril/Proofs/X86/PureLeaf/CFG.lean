module

public import Silmaril.X86.PureLeaf.CFG.Contract.Defs
import Silmaril.Proofs.X86.PureLeaf.Sound
import Silmaril.X86.Open9.Thms
import Silmaril.X86.Ext.Lemmas
import Silmaril.X86.Ext.SymExec
import Init.Omega

public section

namespace Silmaril.Proofs.X86.PureLeaf.CFG

open Silmaril.X86 (Byte Word Reg State MState Flags popWord)
open Silmaril.X86.PureLeaf (FunctionObject RegisterOp WriteReg32 finishRegisters)
open Silmaril.X86.PureLeaf.CFG
open Silmaril.X86.Ext (Cond Sz)
open Silmaril.X86.MemEvent (ext9Accesses)
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.Process (Memory)

private def Holds (known : FlagsKnown) (flags : Flags) : Prop :=
  match known with
  | .unknown => True
  | .carry => flags.carry.isSome = true
  | .comparison => ∀ cond : Cond, (cond.eval flags).isSome = true

private theorem holds_weaken {a b : FlagsKnown} {flags : Flags}
    (le : b.level ≤ a.level) (h : Holds a flags) : Holds b flags := by
  cases a <;> cases b <;> simp [FlagsKnown.level, Holds] at le h ⊢
  · exact h
  · exact h .b
  · exact h

private theorem cond_defined {known : FlagsKnown} {flags : Flags} {c : Cond}
    (h : Holds known flags) (allowed : known.allows c = true) :
    ∃ taken, c.eval flags = some taken := by
  apply Option.isSome_iff_exists.mp
  cases known with
  | unknown => simp [FlagsKnown.allows] at allowed
  | carry =>
    cases c <;> simp [FlagsKnown.allows] at allowed
    · exact h
    · change flags.carry.isSome = true at h
      cases hv : flags.carry <;> simp_all [Silmaril.X86.Ext.Cond.eval, Silmaril.X86.Ext.kNot]
  | comparison => exact h c

private theorem op_holds (op : Op) (known : FlagsKnown) (s : State) (h : Holds known s.flags) :
    Holds (op.flagsAfter known) (op.eval s).flags := by
  cases op with
  | bitTest64 => trivial
  | registers op =>
    cases op <;> first
    | exact h
    | trivial
    | exact fun cond => Silmaril.X86.Ext.eval_subFlagsN_isSome _ _ cond

private theorem op_preserved (op : Op) (s : State) : Preserved s (op.eval s) := by
  refine ⟨?_, fun r ha hc hd => ?_⟩
  · cases op with
    | bitTest64 => rfl
    | registers op => cases op <;> rfl
  · cases op with
    | bitTest64 => rfl
    | registers op =>
      cases op with
      | move32 dst | copy32 dst | move64 dst | zero32 dst | selectGe32 dst =>
        cases dst <;> simp [Op.eval, RegisterOp.eval, WriteReg32.reg, ha, hc, hd]
      | leaArg | andMask | moveRax64 => simp [Op.eval, RegisterOp.eval, ha]
      | setAeAl | zeroExtendAl =>
        simp [Op.eval, RegisterOp.eval, Silmaril.X86.Ext.writeByte, Sz.write, ha]
      | cmpImm8 | cmp64Imm8 | cmpReg64 => rfl

private theorem cover_fits {size start : Nat} {p : Program}
    (h : covers size start p = true) :
    start ≤ size ∧ ∀ node ∈ p, 0 < node.length ∧ node.offset + node.length ≤ size := by
  induction p generalizing start with
  | nil => simp [covers] at h; subst start; simp
  | cons head tail ih =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨bound, rest⟩ := ih h.2
    unfold Node.fallthrough at bound
    refine ⟨by omega, ?_⟩
    intro node mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨h.1.2, bound⟩
    · exact rest node mem

private theorem local_decode {f : FunctionObject} {node : Node}
    (h : node.checkDecode f = true) :
    ∃ i, Silmaril.X86.Open9.decode (node.bytes f) = some (i, node.length) ∧
      node.matches i = true := by
  unfold Node.checkDecode at h
  split at h
  · rename_i i len decoded
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨i, h.1 ▸ decoded, h.2⟩
  · cases h

private theorem base_length {bytes : List Byte} {i : Silmaril.X86.Ext.Instr} {len : Nat}
    (h : Silmaril.X86.Open9.decode bytes = some (.ext8 (.base i), len)) :
    i.length = len := by
  have hd := Silmaril.X86.Open9.decode_ext8 h
  unfold Silmaril.X86.Open.decode at hd
  split at hd
  · rename_i j n h8
    cases hd
    exact (Silmaril.X86.Ext.decode_length (Silmaril.X86.Ext8.decode_base_iff.mp h8)).1.symm
  · split at hd <;> simp_all
  · cases hd

private def ip (base : Word) (offset : Nat) : Word := base + BitVec.ofNat 64 offset

private theorem fallthrough_ip (base : Word) (node : Node) :
    ip base node.offset + BitVec.ofNat 64 node.length = ip base node.fallthrough := by
  simp [ip, Node.fallthrough, BitVec.ofNat_add, BitVec.add_assoc]

private theorem target_ip {base : Word} {node : Node} {target : Nat}
    (rel : (node.displacement target).signExtend 64 = node.delta target) :
    ip base node.offset + BitVec.ofNat 64 node.length + (node.displacement target).signExtend 64 =
      ip base target := by
  rw [fallthrough_ip, rel]
  simp [ip, Node.delta]

private theorem op_exec {op : Op} {i : Silmaril.X86.Ext9.Instr} {known : FlagsKnown}
    {bytes : List Byte} {len : Nat} {s : State} {mem : Memory}
    (head : i ∈ op.instructions) (allowed : op.allowed known = true) (flags : Holds known s.flags)
    (decoded : Silmaril.X86.Open9.decode bytes = some (i, len)) :
    ¬ IsReturn i ∧ ext9Accesses i s len = [] ∧
      Silmaril.X86.Ext9.exec i s mem len =
        .ok { op.eval s with rip := s.rip + BitVec.ofNat 64 len } mem := by
  cases op with
  | registers op =>
    obtain ⟨instr, hi, rfl⟩ := List.mem_map.mp head
    have hlen := base_length decoded
    subst len
    have ready : Silmaril.Proofs.X86.PureLeaf.CmpReady (known == .comparison) s := by
      intro h
      have eq : known = .comparison := beq_iff_eq.mp h
      subst known
      exact flags
    obtain ⟨nr, access, step⟩ :=
      Silmaril.Proofs.X86.PureLeaf.stepOp hi allowed ⟨s, mem⟩ ready
    refine ⟨?_, access, step⟩
    intro ret
    cases instr <;> simp_all [IsReturn]
  | bitTest64 bits index =>
    have eq : i = .new (.bt .q bits index) := by simpa [Op.instructions] using head
    subst i
    exact ⟨id, rfl, rfl⟩

private theorem advance_local {node : Node} {i : Silmaril.X86.Ext9.Instr}
    {bytes : List Byte} {s : State} {mem : Memory} {base : Word}
    (decoded : Silmaril.X86.Open9.decode bytes = some (i, node.length))
    (matchInstr : node.matches i = true) (allowed : node.allowed = true)
    (flags : Holds node.flags s.flags) (nr : node.action ≠ .ret) :
    let current := { s with rip := ip base node.offset }
    let next := node.advance s
    next.1 ∈ node.successors ∧ Holds node.flagsAfter next.2.flags ∧ Preserved s next.2 ∧
      ¬ IsReturn i ∧ ext9Accesses i current node.length = [] ∧
      Silmaril.X86.Ext9.exec i current mem node.length =
        .ok { next.2 with rip := ip base next.1 } mem := by
  cases ha : node.action with
  | ret => exact False.elim (nr ha)
  | op op =>
    have head : i ∈ op.instructions := by simpa [Node.matches, ha] using matchInstr
    have ok : op.allowed node.flags = true := by simpa [Node.allowed, ha] using allowed
    obtain ⟨hn, hx, he⟩ := op_exec (s := { s with rip := ip base node.offset })
      (mem := mem) head ok flags decoded
    have rip_commutes : op.eval { s with rip := ip base node.offset } =
        { op.eval s with rip := ip base node.offset } := by
      cases op with
      | bitTest64 => rfl
      | registers op => cases op <;> rfl
    rw [rip_commutes, fallthrough_ip] at he
    exact ⟨by simp [Node.advance, Node.successors, ha],
      by simpa [Node.advance, Node.flagsAfter, ha] using op_holds op node.flags s flags,
      by simpa [Node.advance, ha] using op_preserved op s, hn, hx,
      by simpa [Node.advance, ha] using he⟩
  | jump target =>
    simp only [Node.matches, ha, Bool.and_eq_true, beq_iff_eq] at matchInstr
    obtain ⟨rel, rfl⟩ := matchInstr
    refine ⟨by simp [Node.advance, Node.successors, ha],
      by simpa [Node.advance, Node.flagsAfter, ha] using flags,
      by simp [Node.advance, ha, Preserved], id, rfl, ?_⟩
    simpa [Node.advance, ha, Silmaril.X86.Ext9.exec, Silmaril.X86.Ext.exec] using
      target_ip (base := base) rel
  | branch cond taken =>
    simp only [Node.matches, ha, Bool.and_eq_true, beq_iff_eq] at matchInstr
    obtain ⟨rel, rfl⟩ := matchInstr
    obtain ⟨value, hv⟩ := cond_defined flags (by simpa [Node.allowed, ha] using allowed)
    have hx := target_ip (base := base) rel
    have hf := fallthrough_ip base node
    rw [hf] at hx
    cases value <;>
      simp [Node.advance, Node.successors, Node.flagsAfter, ha, hv, IsReturn, Preserved,
        flags, ext9Accesses, Silmaril.X86.MemEvent.ext8Accesses,
        Silmaril.X86.MemEvent.extAccesses, Silmaril.X86.Ext9.exec,
        Silmaril.X86.Ext.exec, hf, hx]

private theorem simulate {f : FunctionObject} {p : Program} {base : Word}
    {memory : Memory} {exit : Word} (loaded : Silmaril.X86.Ext.Loaded memory base f.body)
    (layout : covers f.body.length 0 p = true)
    (table : p.all (fun node =>
      node.checkDecode f && node.allowed && node.successors.all (node.checkEdge p)) = true)
    (fuel : Nat) {offset : Nat} {node : Node} {s : State} (find : p.find offset = some node)
    (bound : node.rank < fuel) (flags : Holds node.flags s.flags)
    (slot : memory.readBytes (s.read .rsp).toNat 8 = some (encodeWords [exit])) :
    let m : MState := ⟨{ s with rip := ip base offset }, memory⟩
    ∃ steps result, p.evalFrom fuel offset s = some (steps, result) ∧ Preserved s result ∧
      FirstReturn exit (s.read .rsp).toNat steps m (finishRegisters m exit result) := by
  induction fuel generalizing offset node s with
  | zero => omega
  | succ fuel ih =>
    have nodeOffset : node.offset = offset := beq_iff_eq.mp (List.find?_some (p := fun n : Node => n.offset == offset) find)
    subst offset
    have mem : node ∈ p := List.mem_of_find?_eq_some find
    have fits := (cover_fits layout).2 node mem
    have facts := List.all_eq_true.mp table node mem
    simp only [Bool.and_eq_true] at facts
    obtain ⟨i, decoded, instrMatch⟩ := local_decode facts.1.1
    let m : MState := ⟨{ s with rip := ip base node.offset }, memory⟩
    have fetch : m.memory.fetchBytes m.core.rip.toNat node.length = some (node.bytes f) := by
      rw [show m.core.rip = base + BitVec.ofNat 64 node.offset from rfl,
        Silmaril.X86.Ext.Loaded.toNat_add loaded (offset := node.offset) (by omega)]
      exact Silmaril.X86.Ext.Loaded.fetchBytes_sub loaded fits.1 fits.2
    by_cases isRet : node.action = .ret
    · have hi : i = nearRet := by simpa [Node.matches, isRet] using instrMatch
      subst i
      have exec : Silmaril.X86.Ext9.exec nearRet m.core memory node.length =
          .ok (finishRegisters m exit s).core memory := by
        simp [nearRet, Silmaril.X86.Ext9.exec, Silmaril.X86.Ext.exec, m, popWord, slot,
          finishRegisters, State.write]
      refine ⟨0, s, by simp [Program.evalFrom, find, isRet], ⟨rfl, fun _ _ _ _ => rfl⟩, ?_⟩
      exact .ret fetch decoded rfl
        (Silmaril.X86.Open9.step_of_listed loaded rfl fits.2 decoded exec) rfl
    · obtain ⟨edge, nextFlags, frame, nonreturn, access, exec⟩ :=
        advance_local (base := base) (mem := memory) decoded instrMatch facts.1.2 flags isRet
      have checked := List.all_eq_true.mp facts.2 _ edge
      unfold Node.checkEdge at checked
      split at checked
      · rename_i next nextFind
        have limits := of_decide_eq_true checked
        have stack : (node.advance s).2.read .rsp = s.read .rsp :=
          frame.2 .rsp (by decide) (by decide) (by decide)
        obtain ⟨steps, result, eval, saved, tail⟩ :=
          ih nextFind (by omega) (holds_weaken limits.2 nextFlags) (by rwa [stack])
        rw [stack] at tail
        refine ⟨steps + 1, result, ?_, ⟨saved.1.trans frame.1, ?_⟩, ?_⟩
        · simp [Program.evalFrom, find, isRet, eval]
        · intro r ha hc hd
          exact (saved.2 r ha hc hd).trans (frame.2 r ha hc hd)
        · have step := Silmaril.X86.Open9.step_of_listed loaded (m := m) rfl fits.2 decoded exec
          have finishEq : finishRegisters
              ⟨{ (node.advance s).2 with rip := ip base (node.advance s).1 }, memory⟩ exit result =
              finishRegisters m exit result := by
            unfold finishRegisters
            change MState.mk { result.write .rsp ((node.advance s).2.read .rsp + 8#64)
                with rip := exit } memory = _
            rw [stack]
            rfl
          rw [finishEq] at tail
          exact .next fetch decoded nonreturn access step tail
      · cases checked

theorem check_sound {f : FunctionObject} {p : Program} (h : check f p = true) :
    Correct f p := by
  intro bias m exit mapping call
  simp only [check, Bool.and_eq_true] at h
  let base : Word := BitVec.ofNat 64 (f.atBias bias).base
  have loaded : Silmaril.X86.Ext.Loaded m.memory base f.body := by
    have span := mapping.loaded 0 f.body.length (by simp [FunctionObject.atBias])
    rw [Silmaril.X86.Ext.Loaded, show base.toNat = (f.atBias bias).base from
      by unfold base; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := mapping.fits; omega)]]
    simpa [FunctionObject.atBias] using span
  have entryFlags := h.1.2
  cases find : p.find 0 with
  | some entry =>
    have flags : entry.flags = .unknown := by simpa [find] using entryFlags
    have core : { m.core with rip := ip base 0 } = m.core := by
      simp [ip, base, ← mapping.rip]
    obtain ⟨steps, result, eval, saved, trace⟩ :=
      simulate loaded h.1.1.2 h.2 (entry.rank + 1) find (by omega)
        (by simp [flags, Holds]) call.returnSlot
    rw [core] at trace
    exact ⟨steps, result, by simpa [Program.eval, find] using eval, saved, trace⟩
  | none => simp [find] at entryFlags

theorem result {f : FunctionObject} {p : Program} {spec : State → BitVec 32}
    (h : Correct f p)
    (value : ∀ s steps result, p.eval s = some (steps, result) →
      (result.read .rax).setWidth 32 = spec s) : ResultCorrect f spec := by
  intro bias m exit mapped call
  obtain ⟨steps, result, evaluated, saved, trace⟩ := h mapped call
  exact ⟨steps, result, value _ _ _ evaluated, saved, trace⟩

end Silmaril.Proofs.X86.PureLeaf.CFG
