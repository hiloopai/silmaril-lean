module

public import Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence.Defs
public import Silmaril.Project.Shapes.SysV.Thms
public import Silmaril.X86.FnContract.Thms
import Silmaril.X86.Ext.Lemmas

/-! # Constant leaves on the open machine

The build queries return a constant through one instruction that writes EAX:
`mov eax, imm32` or `xor eax, eax`. GCC `-O2` emits it before `ret`, and `-O0`
inside `push rbp; mov rbp, rsp` and `pop rbp; ret`. `flat_implements` and
`framed_implements` prove that such a placed function implements the constant
meaning on `Open.isa` with a zero-byte and an eight-byte frame. The decodes are
hypotheses, checked by the kernel at each placement.

Each `X86.Ext` step is an open step (`open_step`). Every state before the
return has its stack pointer at or eight bytes below the entry's, so none is
the entry's returned state, whatever the return address is.
-/

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence

open Silmaril.X86 (State MState Word Byte pushWord pushWord_eq_some pushWord_writesOnly
  pushWord_readBytes popWord_of_readBytes)
open Silmaril.X86.Ext (Instr Loaded fetch exec decode)
open Silmaril.Process (Memory)
open Silmaril.Project.Shapes (Placement)
open Silmaril.Project.Shapes.SysV (Implements Enterable)
open Silmaril.X86.FnContract (Returned retOf)
open Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence (signature meaning)
open Silmaril.Machine.LittleEndian (encodeWords)

/-- A fetched and executed `X86.Ext` instruction is one open step. -/
theorem open_step {m : MState} {i : Instr} {n : Nat} {c : State} {mem : Memory}
    (hf : fetch m.memory m.core.rip.toNat = .decoded i n)
    (hx : exec i m.core m.memory = .ok c mem) : Silmaril.X86.Open.step m = some ⟨c, mem⟩ := by
  unfold Silmaril.X86.Open.step
  rw [Silmaril.X86.Ext8.fetch_of_ne_undecodable (by rw [hf]; simp), hf]
  simp [Silmaril.X86.Open.ofResult, hx]

/-- The instruction decoded at an offset of loaded code is fetched there. -/
theorem fetch_at {memory : Memory} {rip base : Word} {code : List Byte} {offset len : Nat}
    {i : Instr} (loaded : Loaded memory base code) (hrip : rip = base + BitVec.ofNat 64 offset)
    (fits : offset + len ≤ code.length)
    (decoded : decode ((code.drop offset).take len) = some (i, len)) :
    fetch memory rip.toNat = .decoded i len := by
  have pos := (Silmaril.X86.Ext.decode_length decoded).2.1
  rw [hrip, loaded.toNat_add (by omega)]
  exact Silmaril.X86.Ext.fetch_eq_decoded_iff.mpr ⟨_, loaded.fetchBytes_sub pos fits, decoded⟩

theorem rip_add {r base : Word} {a b : Nat} (h : r = base + BitVec.ofNat 64 a) :
    r + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [h, BitVec.add_assoc, BitVec.ofNat_add]

/-- A state whose stack pointer is the entry's or eight bytes below it is not
the entry's returned state. -/
theorem not_returned {s m : MState}
    (h : m.core.read .rsp = s.core.read .rsp ∨ m.core.read .rsp = s.core.read .rsp - 8#64) :
    ¬ Returned Silmaril.X86.Open.isa s m := by
  rintro ⟨-, hsp⟩
  change m.core.read .rsp = s.core.read .rsp + 8#64 at hsp
  rcases h with h | h <;> rw [h] at hsp <;> bv_omega

/-- `i` leaves `v` in EAX and changes RIP by its length, memory not at all, and
no other general register. -/
def SetsEax (i : Instr) (v : BitVec 32) : Prop :=
  ∀ (s : State) (memory : Memory), ∃ c : State, exec i s memory = .ok c memory ∧
    c.rip = s.rip + BitVec.ofNat 64 i.length ∧ (c.read .rax).setWidth 32 = v ∧
    ∀ r, r ≠ .rax → c.read r = s.read r

theorem setsEax_movI32 (imm : BitVec 32) : SetsEax (.movI32 .rax imm) imm := by
  intro s memory
  refine ⟨_, Silmaril.X86.Ext.exec_movI32 s memory .rax imm, rfl, ?_, fun r hr => ?_⟩
  · change ((s.write .rax (imm.setWidth 64)).read .rax).setWidth 32 = imm
    rw [State.read_write_same, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  · exact State.read_write_other s .rax r _ hr

theorem setsEax_xor : SetsEax (.alu .d .xor (.reg .rax) .rax) 0#32 := by
  intro s memory
  refine ⟨_, Silmaril.X86.Ext.exec_alu_reg s memory .d .xor .rax .rax (by decide), rfl, ?_,
    fun r hr => ?_⟩
  · show ((Silmaril.X86.Ext.Sz.d.write s .rax _).read .rax).setWidth 32 = 0#32
    simp only [Silmaril.X86.Ext.Sz.write, Silmaril.X86.Ext.AluOp.resultN, State.read_write_same]
    rw [BitVec.xor_self]
    rfl
  · simp [Silmaril.X86.Ext.Sz.write, State.read_write_other s .rax r _ hr]

private theorem instr_length {code : List Byte} {i : Instr} {n : Nat}
    (h : decode code = some (i, n)) : i.length = n :=
  (Silmaril.X86.Ext.decode_length h).1.symm

private theorem calleeSaved_ne :
    ∀ r ∈ Silmaril.X86.sysv64.calleeSaved, r ≠ .rsp ∧ r ≠ .rax := by
  decide

/-- **`i; ret` implements the constant `value`** with a zero-byte frame, when `i`
leaves `value` in EAX. -/
theorem flat_implements {p : Placement} {i : Instr} {n value : Nat}
    (hoff : p.off = 0) (hlen : p.code.length = n + 1)
    (hdec : decode (p.code.take n) = some (i, n))
    (hret : decode (p.code.drop n) = some (.ret, 1))
    (hi : SetsEax i (BitVec.ofNat 32 value))
    (hfit : p.base.toNat + p.code.length + 48 ≤ 2 ^ 64) :
    Implements Silmaril.X86.Open.isa p signature 0 (meaning value) := by
  refine ⟨Enterable.of_fits (fun _ => trivial) (by decide) (by omega) (by omega),
    ⟨.nil, trivial⟩, ?_⟩
  rintro m - abi ⟨a, call, -⟩
  obtain ⟨loaded, rip0⟩ := call.entered
  have rip0 : m.core.rip = p.base + BitVec.ofNat 64 0 := by
    rw [rip0, Placement.entry, hoff]
  -- the EAX instruction
  obtain ⟨c, hx, crip, crax, cother⟩ := hi m.core m.memory
  have step1 : Silmaril.X86.Open.step m = some ⟨c, m.memory⟩ :=
    open_step (fetch_at (offset := 0) (len := n) loaded rip0 (by omega) (by simpa using hdec)) hx
  have csp : c.read .rsp = m.core.read .rsp := cother .rsp (by decide)
  -- ret
  have rip1 : c.rip = p.base + BitVec.ofNat 64 n := by
    rw [crip, instr_length hdec, rip_add rip0, Nat.zero_add]
  let fin : State := { c.write .rsp (c.read .rsp + 8#64) with rip := retOf m.core m.memory }
  have hx2 : exec .ret c m.memory = .ok fin m.memory := by
    have slot : m.memory.readBytes (c.read .rsp).toNat 8 =
        some (encodeWords [retOf m.core m.memory]) := by
      rw [csp]
      exact abi.returnAddress
    rw [Silmaril.X86.Ext.exec_ret]
    simp only [Silmaril.X86.Insn.exec, popWord_of_readBytes slot, Option.map_some]
    rfl
  have tail : (p.code.drop n).take 1 = p.code.drop n :=
    List.take_of_length_le (by simp [hlen])
  have step2 : Silmaril.X86.Open.step ⟨c, m.memory⟩ = some ⟨fin, m.memory⟩ :=
    open_step (fetch_at (offset := n) (len := 1) loaded rip1 (by omega) (by rw [tail]; exact hret))
      hx2
  refine ⟨⟨fin, m.memory⟩,
    .step (not_returned (.inl rfl)) step1 (.step (not_returned (.inl csp)) step2 (.refl _)),
    rfl, ⟨rfl, ?_, fun r hr => ?_⟩, Memory.WritesWithin.refl _ _, fun _ _ _ => ⟨_, rfl, ?_⟩⟩
  · change (c.write .rsp (c.read .rsp + 8#64)).read .rsp = _
    rw [State.read_write_same, csp]
  · obtain ⟨hsp, hax⟩ := calleeSaved_ne r hr
    change (c.write .rsp (c.read .rsp + 8#64)).read r = _
    rw [State.read_write_other _ _ _ _ hsp, cother r hax]
  · change ((c.write .rsp (c.read .rsp + 8#64)).read .rax).setWidth 32 = _
    rw [State.read_write_other _ _ _ _ (by decide), crax]

/-- **`push rbp; mov rbp, rsp; i; pop rbp; ret` implements the constant
`value`** with an eight-byte frame, the saved RBP, when `i` leaves `value` in
EAX. -/
theorem framed_implements {p : Placement} {i : Instr} {n value : Nat}
    (hoff : p.off = 0) (hlen : p.code.length = n + 6)
    (hpush : decode (p.code.take 1) = some (.push .rbp, 1))
    (hmov : decode ((p.code.drop 1).take 3) = some (.mov .q (.reg .rbp) .rsp, 3))
    (hdec : decode ((p.code.drop 4).take n) = some (i, n))
    (hpop : decode ((p.code.drop (4 + n)).take 1) = some (.pop .rbp, 1))
    (hret : decode (p.code.drop (5 + n)) = some (.ret, 1))
    (hi : SetsEax i (BitVec.ofNat 32 value))
    (hfit : p.base.toNat + p.code.length + 56 ≤ 2 ^ 64) :
    Implements Silmaril.X86.Open.isa p signature 8 (meaning value) := by
  refine ⟨Enterable.of_fits (fun _ => trivial) (by decide) (by omega) (by omega),
    ⟨.nil, trivial⟩, ?_⟩
  rintro m - abi ⟨a, call, -⟩
  obtain ⟨loaded, rip0⟩ := call.entered
  have rip0 : m.core.rip = p.base + BitVec.ofNat 64 0 := by
    rw [rip0, Placement.entry, hoff]
  have room : 8 ≤ (m.core.read .rsp).toNat := call.room
  have apart := call.apart
  unfold Silmaril.Project.Shapes.SysV.rspOf at apart
  have slot : (m.core.read .rsp - 8#64).toNat = (m.core.read .rsp).toNat - 8 := by
    have := (m.core.read .rsp).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have writable : m.memory.Permitted .write (m.core.read .rsp - 8#64).toNat 8 := by
    rw [slot]
    exact Silmaril.X86.Ext.Memory.Permitted.sub call.write (by decide)
      (by unfold Silmaril.Project.Shapes.SysV.rspOf; omega)
      (by unfold Silmaril.Project.Shapes.SysV.rspOf; omega)
  have readable : m.memory.Permitted .read (m.core.read .rsp - 8#64).toNat 8 := by
    rw [slot]
    exact Silmaril.X86.Ext.Memory.Permitted.sub call.read (by decide)
      (by unfold Silmaril.Project.Shapes.SysV.rspOf; omega)
      (by unfold Silmaril.Project.Shapes.SysV.rspOf; omega)
  -- The push writes only the slot, which is apart from the code and the return word.
  obtain ⟨M', pushed⟩ : ∃ M', pushWord m.core m.memory (m.core.read .rbp) =
      some (m.core.write .rsp (m.core.read .rsp - 8#64), M') := ⟨_, pushWord_eq_some writable⟩
  have within := (Memory.writesOnly_iff_writesWithin _ _ _ _).1 (pushWord_writesOnly pushed)
  have loaded' : Loaded M' p.base p.code := by
    unfold Loaded
    rw [within.fetchBytes (fun o ho => by rw [slot]; omega)]
    exact loaded
  -- push rbp
  let c1 : State :=
    { m.core.write .rsp (m.core.read .rsp - 8#64) with rip := m.core.rip + BitVec.ofNat 64 1 }
  have hx0 : exec (.push .rbp) m.core m.memory = .ok c1 M' := by
    rw [Silmaril.X86.Ext.exec_push]
    simp only [Silmaril.X86.Insn.exec, pushed, Option.map_some]
    rfl
  have step0 : Silmaril.X86.Open.step m = some ⟨c1, M'⟩ :=
    open_step (fetch_at (offset := 0) (len := 1) loaded rip0 (by omega) (by simpa using hpush)) hx0
  have sp1 : c1.read .rsp = m.core.read .rsp - 8#64 :=
    State.read_write_same m.core .rsp (m.core.read .rsp - 8#64)
  -- mov rbp, rsp
  have rip1 : c1.rip = p.base + BitVec.ofNat 64 1 := rip_add rip0
  let c2 : State := { c1.write .rbp (c1.read .rsp) with rip := c1.rip + BitVec.ofNat 64 3 }
  have hx1 : exec (.mov .q (.reg .rbp) .rsp) c1 M' = .ok c2 M' := by
    rw [Silmaril.X86.Ext.exec_mov_reg]
    rfl
  have step1 : Silmaril.X86.Open.step ⟨c1, M'⟩ = some ⟨c2, M'⟩ :=
    open_step (fetch_at (offset := 1) (len := 3) loaded' rip1 (by omega) hmov) hx1
  have sp2 : c2.read .rsp = m.core.read .rsp - 8#64 := by
    change (c1.write .rbp (c1.read .rsp)).read .rsp = _
    rw [State.read_write_other _ _ _ _ (by decide), sp1]
  -- the EAX instruction
  have rip2 : c2.rip = p.base + BitVec.ofNat 64 4 := rip_add rip1
  obtain ⟨c3, hx2, c3rip, c3rax, c3other⟩ := hi c2 M'
  have step2 : Silmaril.X86.Open.step ⟨c2, M'⟩ = some ⟨c3, M'⟩ :=
    open_step (fetch_at (offset := 4) (len := n) loaded' rip2 (by omega) hdec) hx2
  have sp3 : c3.read .rsp = m.core.read .rsp - 8#64 := (c3other .rsp (by decide)).trans sp2
  -- pop rbp
  have rip3 : c3.rip = p.base + BitVec.ofNat 64 (4 + n) := by
    rw [c3rip, instr_length hdec, rip_add rip2]
  have saved : M'.readBytes (c3.read .rsp).toNat 8 = some (encodeWords [m.core.read .rbp]) := by
    rw [sp3]
    exact pushWord_readBytes pushed readable
  let c4 : State := { (c3.write .rsp (c3.read .rsp + 8#64)).write .rbp (m.core.read .rbp) with
    rip := c3.rip + BitVec.ofNat 64 1 }
  have hx3 : exec (.pop .rbp) c3 M' = .ok c4 M' := by
    rw [Silmaril.X86.Ext.exec_pop]
    simp only [Silmaril.X86.Insn.exec, popWord_of_readBytes saved, Option.map_some]
    rfl
  have step3 : Silmaril.X86.Open.step ⟨c3, M'⟩ = some ⟨c4, M'⟩ :=
    open_step (fetch_at (offset := 4 + n) (len := 1) loaded' rip3 (by omega) hpop) hx3
  have sp4 : c4.read .rsp = m.core.read .rsp := by
    change ((c3.write .rsp (c3.read .rsp + 8#64)).write .rbp (m.core.read .rbp)).read .rsp = _
    rw [State.read_write_other _ _ _ _ (by decide), State.read_write_same, sp3,
      BitVec.sub_add_cancel]
  -- ret
  have rip4 : c4.rip = p.base + BitVec.ofNat 64 (5 + n) := by
    change c3.rip + BitVec.ofNat 64 1 = _
    rw [rip_add rip3, show 4 + n + 1 = 5 + n by omega]
  have retSlot : M'.readBytes (c4.read .rsp).toNat 8 =
      some (encodeWords [retOf m.core m.memory]) := by
    rw [sp4, within.readBytes (fun o ho => by rw [slot]; omega)]
    exact abi.returnAddress
  let fin : State := { c4.write .rsp (c4.read .rsp + 8#64) with rip := retOf m.core m.memory }
  have hx4 : exec .ret c4 M' = .ok fin M' := by
    rw [Silmaril.X86.Ext.exec_ret]
    simp only [Silmaril.X86.Insn.exec, popWord_of_readBytes retSlot, Option.map_some]
    rfl
  have tail : (p.code.drop (5 + n)).take 1 = p.code.drop (5 + n) :=
    List.take_of_length_le (by simp only [List.length_drop, hlen]; omega)
  have step4 : Silmaril.X86.Open.step ⟨c4, M'⟩ = some ⟨fin, M'⟩ :=
    open_step (fetch_at (offset := 5 + n) (len := 1) loaded' rip4 (by omega)
      (by rw [tail]; exact hret)) hx4
  -- the five steps reach the first return
  have c4read (r : Silmaril.X86.Reg) (hsp : r ≠ .rsp) (hbp : r ≠ .rbp) : c4.read r = c3.read r := by
    change ((c3.write .rsp (c3.read .rsp + 8#64)).write .rbp (m.core.read .rbp)).read r = _
    rw [State.read_write_other _ _ _ _ hbp, State.read_write_other _ _ _ _ hsp]
  refine ⟨⟨fin, M'⟩,
    .step (not_returned (.inl rfl)) step0 <|
    .step (not_returned (.inr sp1)) step1 <|
    .step (not_returned (.inr sp2)) step2 <|
    .step (not_returned (.inr sp3)) step3 <|
    .step (not_returned (.inl sp4)) step4 (.refl _),
    rfl, ⟨rfl, ?_, fun r hr => ?_⟩, ?_, fun _ _ _ => ⟨_, rfl, ?_⟩⟩
  · change (c4.write .rsp (c4.read .rsp + 8#64)).read .rsp = _
    rw [State.read_write_same, sp4]
  · obtain ⟨hsp, hax⟩ := calleeSaved_ne r hr
    change (c4.write .rsp (c4.read .rsp + 8#64)).read r = _
    rw [State.read_write_other _ _ _ _ hsp]
    by_cases hbp : r = .rbp
    · subst hbp
      change ((c3.write .rsp (c3.read .rsp + 8#64)).write .rbp (m.core.read .rbp)).read .rbp = _
      rw [State.read_write_same]
    · rw [c4read r hsp hbp, c3other r hax]
      change (c1.write .rbp (c1.read .rsp)).read r = _
      rw [State.read_write_other _ _ _ _ hbp]
      change (m.core.write .rsp (m.core.read .rsp - 8#64)).read r = _
      rw [State.read_write_other _ _ _ _ hsp]
  · exact within.mono fun l hl => by
      show Silmaril.Project.Shapes.SysV.StackBelow m 8 l
      unfold Silmaril.Project.Shapes.SysV.StackBelow Silmaril.Project.Shapes.SysV.rspOf
      rw [slot] at hl
      omega
  · change ((c4.write .rsp (c4.read .rsp + 8#64)).read .rax).setWidth 32 = _
    rw [State.read_write_other _ _ _ _ (by decide), c4read .rax (by decide) (by decide), c3rax]

end Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence
