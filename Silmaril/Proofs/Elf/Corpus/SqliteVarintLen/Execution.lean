module

public import Silmaril.Elf.Corpus.SqliteVarintLen.Defs
import Silmaril.X86.PureLeaf.Listing.Thms
import Silmaril.X86.PureLeaf.Loop.Thms
import Silmaril.X86.Ext.Lemmas
import Silmaril.Prelude.ShiftCount.Thms
public meta import Lean.Elab.Tactic
import Init.Omega

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteVarintLen

open Silmaril.X86
open Silmaril.X86.PureLeaf
open Silmaril.X86.PureLeaf.Listing
open Silmaril.Elf.Corpus.SqliteVarintLen

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private def remaining (v : Word) : Nat := Prelude.ShiftCount.increments 6 v.toNat
private abbrev divided (v : Word) : Word := v >>> 7

private theorem remaining_step (v : Word) :
    remaining v = if divided v = 0#64 then 0 else 1 + remaining (divided v) := by
  unfold remaining
  rw [Prelude.ShiftCount.increments_eq]
  have quotient : (divided v).toNat = v.toNat / Prelude.ShiftCount.radix 6 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  rw [← quotient]
  simp only [BitVec.toNat_eq, BitVec.toNat_zero]

private theorem divided_zero (v : Word) : divided v = 0#64 ↔ v.toNat < 128 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero]
  exact Nat.div_eq_zero_iff_lt (by decide)

private theorem divided_small (v : Word) : (divided v).toNat < 128 ↔ v.toNat < 16384 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide)]

private theorem len_bound (v : Word) : length v ≤ 10 := by
  have h := (Prelude.ShiftCount.increments_le_iff 6 v.toNat 9).2
    (show v.toNat < 2^70 by have := v.isLt; omega)
  change 1 + remaining v ≤ 10
  change remaining v ≤ 9 at h
  omega

private def tick (s : State) (n : Nat) : State :=
  { s with rip := s.rip + BitVec.ofNat 64 n }

private def write (s : State) (r : Reg) (v : Word) (n : Nat) : State :=
  tick (s.write r v) n

private def shr (s : State) (r : Reg) : State :=
  { write s r (divided (s.read r)) 4 with flags := Ext.ShiftOp.flags .shr (s.read r) 7 s.flags }

private def bump (s : State) (useInc : Bool) : State :=
  let old := (s.read .rax).setWidth 32
  let flags := if useInc then Ext.incFlagsN old s.flags else Ext.addFlagsN old 1
  { write s .rax ((old + 1).setWidth 64) (if useInc then 2 else 3) with flags := flags }

private def cmp (s : State) (v : Word) : State :=
  { tick s 7 with flags := Ext.subFlagsN (s.read .rdi) v }

private def go (s : State) (dest : Word) : State := { s with rip := dest }

private def jump (s : State) (rel : BitVec 8) (taken : Bool) : State :=
  go s (if taken then s.rip + 2#64 + rel.signExtend 64 else s.rip + 2#64)

private theorem jump_to {s : State} {rel : BitVec 8} {dest : Word}
    (pc : (jump s rel true).rip = dest) : jump s rel true = go s dest :=
  congrArg (go s) pc

private theorem branch {c : Ext.Cond} (s : State) (mem : Silmaril.Process.Memory)
    (rel : BitVec 8) (taken : Bool) (flags : c.eval s.flags = some taken) :
    Ext9.exec (ins (.jcc8 c rel)) s mem 2 = .ok (jump s rel taken) mem := by
  cases taken <;> simp [Ext9.exec, Ext8.exec, Ext.exec, flags, jump, go]

private theorem shr_eq (s : State) (r : Reg) :
    Ext.Cond.e.eval (shr s r).flags = some (divided (s.read r) == 0#64) := rfl

private theorem shr_ne (s : State) (r : Reg) :
    Ext.Cond.ne.eval (shr s r).flags = some (divided (s.read r) != 0#64) := rfl

private theorem cmp_lt (s : State) (h : (s.read .rdi).toNat < 128) :
    Ext.Cond.b.eval (cmp s 128).flags = some true := by
  simp [cmp, Ext.eval_after_cmp_q, Ext.Cond.afterCmp, BitVec.ult_eq_decide, h]

private theorem cmp_ge (s : State) (h : ¬ (s.read .rdi).toNat < 128) :
    Ext.Cond.b.eval (cmp s 128).flags = some false := by
  simp [cmp, Ext.eval_after_cmp_q, Ext.Cond.afterCmp, BitVec.ult_eq_decide, h]

private theorem cmp_large (s : State) (h : ¬ (s.read .rdi).toNat < 16384) :
    Ext.Cond.a.eval (cmp s 16383).flags = some true := by
  have gt : ¬ (s.read .rdi).toNat ≤ 16383 := by omega
  simp [cmp, Ext.eval_after_cmp_q, Ext.Cond.afterCmp, BitVec.ule_eq_decide, gt]

private theorem cmp_small (s : State) (h : (s.read .rdi).toNat < 16384) :
    Ext.Cond.a.eval (cmp s 16383).flags = some false := by
  have le : (s.read .rdi).toNat ≤ 16383 := by omega
  simp [cmp, Ext.eval_after_cmp_q, Ext.Cond.afterCmp, BitVec.ule_eq_decide, le]

private theorem tick_rip (s : State) (n : Nat) : (tick s n).rip = s.rip + BitVec.ofNat 64 n := rfl
private theorem write_rip (s : State) (r : Reg) (v : Word) (n : Nat) :
    (write s r v n).rip = s.rip + BitVec.ofNat 64 n := rfl
private theorem shr_rip (s : State) (r : Reg) : (shr s r).rip = s.rip + 4#64 := rfl
private theorem bump_rip (s : State) (b : Bool) :
    (bump s b).rip = s.rip + BitVec.ofNat 64 (if b then 2 else 3) := rfl
private theorem cmp_rip (s : State) (v : Word) : (cmp s v).rip = s.rip + 7#64 := rfl

private theorem jump_rip (s : State) (rel : BitVec 8) (taken : Bool) :
    (jump s rel taken).rip = s.rip + (if taken then 2#64 + rel.signExtend 64 else 2#64) := by
  cases taken <;> simp [jump, go, BitVec.add_assoc]

local macro "at_offset" pc:ident : tactic =>
  `(tactic|
    (simp (config := { zetaDelta := true }) only [tick_rip, write_rip, shr_rip, bump_rip, cmp_rip,
       jump_rip, ($pc:term), BitVec.add_zero, BitVec.add_assoc, ite_true, ite_false] <;>
      first | rfl | (congr 1; decide)))

local macro "via" syntaxProof:ident code:ident index:num off:num image:ident pc:ident
    "to" after:term "using" exec:tacticSeq : tactic =>
  `(tactic|
    refine Silmaril.X86.PureLeaf.Listing.next (e := $code[$index]'(by decide)) (t := $after)
      $syntaxProof (List.getElem_mem (l := $code) (n := $index) (by decide))
      $image (by change _ = _ + BitVec.ofNat 64 $off; at_offset $pc)
      (by exact id) rfl (by $exec) ?_)

private theorem save_write {scratch : List Reg} {entry s : State} {dst : Reg}
    (saved : Preserves scratch entry s) (dstWritable : dst ∈ scratch) (v : Word) (n : Nat) :
    Preserves scratch entry (write s dst v n) := by
  refine ⟨saved.1, fun r outside => ?_⟩
  have ne : r ≠ dst := fun eq => outside (eq ▸ dstWritable)
  simpa [write, tick, State.read, State.write, Silmaril.Machine.RegisterFile.write, ne]
    using saved.2 r outside

private theorem save_shift {scratch : List Reg} {entry s : State} {dst : Reg}
    (saved : Preserves scratch entry s) (dstWritable : dst ∈ scratch) :
    Preserves scratch entry (shr s dst) :=
  save_write saved dstWritable (divided (s.read dst)) 4

private theorem save_bump {scratch : List Reg} {entry s : State}
    (saved : Preserves scratch entry s) (rax : Reg.rax ∈ scratch) (b : Bool) :
    Preserves scratch entry (bump s b) :=
  save_write saved rax (((s.read .rax).setWidth 32 + 1#32).setWidth 64) (if b then 2 else 3)

private theorem go_read (s : State) (dest : Word) (r : Reg) :
    (go s dest).read r = s.read r := rfl

private theorem save_jump {scratch : List Reg} {entry s : State}
    (saved : Preserves scratch entry s) (rel : BitVec 8) (taken : Bool) :
    Preserves scratch entry (jump s rel taken) := saved

private theorem save_go {scratch : List Reg} {entry s : State}
    (saved : Preserves scratch entry s) (dest : Word) :
    Preserves scratch entry (go s dest) := saved

private theorem rsp_saved {s entry : State} {scratch : List Reg} (saved : Preserves scratch entry s)
    (rsp : Reg.rsp ∉ scratch) : s.read .rsp = entry.read .rsp := saved.2 .rsp rsp

private theorem start_frame (scratch : List Reg) (s : State) : Preserves scratch s s :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem bump_count (s : State) (useInc : Bool) (small : (s.read .rax).toNat < 2^32 - 1) :
    ((bump s useInc).read .rax).toNat = (s.read .rax).toNat + 1 := by
  change (((s.read .rax).setWidth 32 + 1#32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_add, BitVec.toNat_setWidth]
  change ((s.read .rax).toNat % 2^32 + 1) % 2^32 = _
  omega

private theorem result_value {s : State} {n : Nat} (h : (s.read .rax).toNat = n) :
    s.read .rax = BitVec.ofNat 64 n := by simp [← h, BitVec.ofNat_toNat]

private def ResultFrame (m : MState) (exit : Word) (scratch : List Reg) (final : MState) : Prop :=
  ∃ s, Preserves scratch m.core s ∧ s.read .rax = BitVec.ofNat 64 (length (m.core.read .rdi)) ∧
    final = finishRegisters m exit s

private theorem complete {m start : MState} {exit : Word} {scratch : List Reg} {p budget : Nat}
    (seg : Loop.Prefix exit (m.core.read .rsp).toNat p m start)
    (run : ∃ n final, n < budget ∧ ResultFrame m exit scratch final ∧
      CFG.FirstReturn exit (m.core.read .rsp).toNat n start final) :
    ∃ n s, n + 1 ≤ p + budget ∧ Preserves scratch m.core s ∧
      s.read .rax = BitVec.ofNat 64 (length (m.core.read .rdi)) ∧
      CFG.FirstReturn exit (m.core.read .rsp).toNat n m (finishRegisters m exit s) := by
  obtain ⟨n, _, bound, ⟨s, frame, value, rfl⟩, trace⟩ := run
  exact ⟨n + p, s, by omega, frame, value, seg trace⟩

private theorem gcc_loop {bias : Nat} {m : MState} {exit : Word}
    (mapped : EntryMapped gccObject bias m) (call : CallReady m exit)
    {s : State} (pc : s.rip = base gccObject bias + 16#64)
    (saved : Preserves gccScratch m.core s) (nonzero : s.read .rdi ≠ 0#64)
    (count : (s.read .rax).toNat + (1 + remaining (s.read .rdi)) = length (m.core.read .rdi)) :
    ∃ n final, n < 3 * (1 + remaining (s.read .rdi)) + 1 ∧ ResultFrame m exit gccScratch final ∧
      CFG.FirstReturn exit (m.core.read .rsp).toNat n ⟨s, m.memory⟩ final := by
  have image := loaded mapped
  have syntaxOk := Loop.check_listing gcc_admits
  have limit := len_bound (m.core.read .rdi)
  let Inv (b : Nat) (c : MState) :=
    c.memory = m.memory ∧ c.core.rip = base gccObject bias + 16#64 ∧
    Preserves gccScratch m.core c.core ∧ c.core.read .rdi ≠ 0#64 ∧
    (c.core.read .rax).toNat + (1 + remaining (c.core.read .rdi)) = length (m.core.read .rdi) ∧
    b = 3 * (1 + remaining (c.core.read .rdi)) + 1
  refine Loop.firstReturn (I := Inv) ?_ ⟨rfl, pc, saved, nonzero, count, rfl⟩
  intro budget current inv
  rcases current with ⟨s, memory⟩
  dsimp only [Inv] at inv
  obtain ⟨rfl, pc, saved, _, count, rfl⟩ := inv
  change (s.read .rax).toNat + (1 + remaining (s.read .rdi)) = _ at count
  change s.rip = _ at pc
  let nextCount := bump s false
  let shifted := shr nextCount .rdi
  have carryCount : (nextCount.read .rax).toNat = (s.read .rax).toNat + 1 :=
    bump_count s false (by omega)
  have shiftIn : nextCount.read .rdi = s.read .rdi := rfl
  have shiftOut : shifted.read .rdi = divided (s.read .rdi) := rfl
  have shiftedSaved : Preserves gccScratch m.core shifted :=
    save_shift (save_bump saved (by decide) false) (by decide)
  have cnt := remaining_step (s.read .rdi)
  by_cases z : divided (s.read .rdi) = 0#64
  · let beforeRet := jump shifted 0xf7 false
    have saved' := save_jump shiftedSaved 0xf7 false
    have stepBranch : Ext.Cond.ne.eval shifted.flags = some false := by
      rw [shr_ne, shiftIn, z]
      decide
    have isValue : (beforeRet.read .rax).toNat = length (m.core.read .rdi) := by
      simp only [z, ite_true] at cnt
      change (nextCount.read .rax).toNat = _
      omega
    refine Or.inl ⟨3, finishRegisters m exit beforeRet, by omega,
      ⟨beforeRet, saved', result_value isValue, rfl⟩, ?_⟩
    via syntaxOk gccCode 4 16 image pc to nextCount using rfl
    via syntaxOk gccCode 5 19 image pc to shifted using rfl
    via syntaxOk gccCode 6 23 image pc to beforeRet using exact branch _ _ _ _ stepBranch
    exact ret (e := gccCode[7]) syntaxOk (List.getElem_mem (by decide)) rfl image
      (by change _ = _ + 25#64; at_offset pc) call (rsp_saved saved' (by decide))
  · let head := base gccObject bias + 16#64
    let next := go shifted head
    have back : jump shifted 0xf7 true = next := by
      apply jump_to
      change (jump shifted 0xf7 true).rip = base gccObject bias + 16#64
      at_offset pc
    have saved' := save_go shiftedSaved head
    have stepBranch : Ext.Cond.ne.eval shifted.flags = some true := by
      rw [shr_ne, shiftIn]
      simp [z]
    have stepCount : (next.read .rax).toNat + (1 + remaining (next.read .rdi)) =
        length (m.core.read .rdi) := by
      simp only [z, ite_false] at cnt
      have shiftCount : shifted.read .rax = nextCount.read .rax := rfl
      simp only [next, go_read, shiftOut, shiftCount]
      omega
    refine Or.inr ⟨3 * (1 + remaining (divided (s.read .rdi))) + 1, 3, ⟨next, m.memory⟩,
      ?_, ?_, ?_, ⟨rfl, rfl, saved', ?_, stepCount, ?_⟩⟩
    · simp only [z, ite_false] at cnt
      omega
    · simp only [z, ite_false] at cnt
      omega
    · intro k final tail
      via syntaxOk gccCode 4 16 image pc to nextCount using rfl
      via syntaxOk gccCode 5 19 image pc to shifted using rfl
      via syntaxOk gccCode 6 23 image pc to next using rw [← back]; exact branch _ _ _ _ stepBranch
      exact tail
    · change next.read .rdi ≠ 0#64
      simpa only [next, go_read, shiftOut] using z
    · change _ = 3 * (1 + remaining (next.read .rdi)) + 1
      simp only [next, go_read, shiftOut]

private theorem clang_loop {bias : Nat} {m : MState} {exit : Word}
    (mapped : EntryMapped clangObject bias m) (call : CallReady m exit)
    {s : State} (pc : s.rip = base clangObject bias + 32#64)
    (saved : Preserves clangScratch m.core s) (same : s.read .rcx = s.read .rdi)
    (large : ¬ (s.read .rdi).toNat < 128)
    (count : (s.read .rax).toNat + remaining (s.read .rdi) = length (m.core.read .rdi)) :
    ∃ n final, n < 5 * remaining (s.read .rdi) + 1 ∧ ResultFrame m exit clangScratch final ∧
      CFG.FirstReturn exit (m.core.read .rsp).toNat n ⟨s, m.memory⟩ final := by
  have image := loaded mapped
  have syntaxOk := Loop.check_listing clang_admits
  have limit := len_bound (m.core.read .rdi)
  let Inv (b : Nat) (c : MState) :=
    c.memory = m.memory ∧ c.core.rip = base clangObject bias + 32#64 ∧
    Preserves clangScratch m.core c.core ∧ c.core.read .rcx = c.core.read .rdi ∧
    ¬ (c.core.read .rdi).toNat < 128 ∧
    (c.core.read .rax).toNat + remaining (c.core.read .rdi) = length (m.core.read .rdi) ∧
    b = 5 * remaining (c.core.read .rdi) + 1
  refine Loop.firstReturn (I := Inv) ?_ ⟨rfl, pc, saved, same, large, count, rfl⟩
  intro budget current inv
  rcases current with ⟨s, memory⟩
  dsimp only [Inv] at inv
  obtain ⟨rfl, pc, saved, same, large, count, rfl⟩ := inv
  change (s.read .rax).toNat + remaining (s.read .rdi) = _ at count
  change s.rip = _ at pc
  change s.read .rcx = s.read .rdi at same
  change ¬ (s.read .rdi).toNat < 128 at large
  let shifted := shr s .rcx
  let nextCount := bump shifted true
  let flags := cmp nextCount 16383
  let copied := write flags .rdi (flags.read .rcx) 3
  have nonzero := (not_congr (divided_zero (s.read .rdi))).mpr large
  have cnt : remaining (s.read .rdi) = 1 + remaining (divided (s.read .rdi)) := by
    rw [remaining_step (s.read .rdi), ite_eq_right nonzero]
  have carryCount : (nextCount.read .rax).toNat = (s.read .rax).toNat + 1 :=
    bump_count shifted true (by change (s.read .rax).toNat < _; omega)
  have cmpIn : nextCount.read .rdi = s.read .rdi := rfl
  have shiftOut : copied.read .rdi = divided (s.read .rdi) := by
    change divided (s.read .rcx) = _
    rw [same]
  have copySame : copied.read .rcx = copied.read .rdi := rfl
  have afterBump := save_bump (save_shift saved (show Reg.rcx ∈ clangScratch by decide))
    (by decide) true
  have frame' : Preserves clangScratch m.core copied :=
    save_write (s := flags) afterBump (by decide) (flags.read .rcx) 3
  by_cases small : (s.read .rdi).toNat < 16384
  · let beforeRet := jump copied 0xee false
    have retFrame : Preserves clangScratch m.core beforeRet := frame'
    have stepBranch : Ext.Cond.a.eval copied.flags = some false :=
      cmp_small nextCount (by rwa [cmpIn])
    have last : remaining (divided (s.read .rdi)) = 0 := by
      rw [remaining_step, ite_eq_left ((divided_zero _).2 ((divided_small _).2 small))]
    have isValue : (beforeRet.read .rax).toNat = length (m.core.read .rdi) := by
      change (nextCount.read .rax).toNat = _
      omega
    refine Or.inl ⟨5, finishRegisters m exit beforeRet, by omega,
      ⟨beforeRet, retFrame, result_value isValue, rfl⟩, ?_⟩
    via syntaxOk clangCode 5 32 image pc to shifted using rfl
    via syntaxOk clangCode 6 36 image pc to nextCount using rfl
    via syntaxOk clangCode 7 38 image pc to flags using rfl
    via syntaxOk clangCode 8 45 image pc to copied using rfl
    via syntaxOk clangCode 9 48 image pc to beforeRet using exact branch _ _ _ _ stepBranch
    exact ret (e := clangCode[10]) syntaxOk (List.getElem_mem (by decide)) rfl image
      (by change _ = _ + 50#64; at_offset pc)
      call (rsp_saved retFrame (by decide))
  · let head := base clangObject bias + 32#64
    let next := go copied head
    have back : jump copied 0xee true = next := by
      apply jump_to
      change (jump copied 0xee true).rip = base clangObject bias + 32#64
      at_offset pc
    have stepBranch : Ext.Cond.a.eval copied.flags = some true :=
      cmp_large nextCount (by rwa [cmpIn])
    have copyCount : copied.read .rax = nextCount.read .rax := rfl
    have nextCountEq : (next.read .rax).toNat + remaining (next.read .rdi) =
        length (m.core.read .rdi) := by
      simp only [next, go_read, shiftOut, copyCount]
      omega
    have nextFrame := save_go frame' head
    have nextSame : next.read .rcx = next.read .rdi := by
      simpa only [next, go_read] using copySame
    refine Or.inr ⟨5 * remaining (divided (s.read .rdi)) + 1, 5, ⟨next, m.memory⟩,
      by omega, by omega, ?_, ⟨rfl, rfl, nextFrame, nextSame, ?_, nextCountEq, ?_⟩⟩
    · intro k final tail
      via syntaxOk clangCode 5 32 image pc to shifted using rfl
      via syntaxOk clangCode 6 36 image pc to nextCount using rfl
      via syntaxOk clangCode 7 38 image pc to flags using rfl
      via syntaxOk clangCode 8 45 image pc to copied using rfl
      via syntaxOk clangCode 9 48 image pc to next using rw [← back]; exact branch _ _ _ _ stepBranch
      exact tail
    · change ¬ (next.read .rdi).toNat < 128
      simpa only [next, go_read, shiftOut, divided_small] using small
    · change _ = 5 * remaining (next.read .rdi) + 1
      simp only [next, go_read, shiftOut]

theorem gcc : Correct gccObject gccScratch 32 := by
  intro bias m exit mapped call
  have image := loaded mapped
  have syntaxOk := Loop.check_listing gcc_admits
  have pc := mapped.rip
  change m.core.rip = base gccObject bias at pc
  have saved := start_frame gccScratch m.core
  let shifted := shr m.core .rdi
  let init := write shifted .rax 1 5
  have cnt := remaining_step (m.core.read .rdi)
  have limit := len_bound (m.core.read .rdi)
  by_cases z : divided (m.core.read .rdi) = 0#64
  · let beforeRet := jump init 0x15 true
    have retFrame : Preserves gccScratch m.core beforeRet :=
      save_write (save_shift saved (show Reg.rdi ∈ gccScratch by decide))
        (show Reg.rax ∈ gccScratch by decide) 1 5
    have stepBranch : Ext.Cond.e.eval init.flags = some true := by
      change Ext.Cond.e.eval shifted.flags = _
      rw [shr_eq, z]
      decide
    have isValue : (beforeRet.read .rax).toNat = length (m.core.read .rdi) := by
      simp [z] at cnt
      change 1 = 1 + remaining (m.core.read .rdi)
      omega
    refine ⟨3, beforeRet, by decide, retFrame, result_value isValue, ?_⟩
    via syntaxOk gccCode 0 0 image pc to shifted using rfl
    via syntaxOk gccCode 1 4 image pc to init using rfl
    via syntaxOk gccCode 2 9 image pc to beforeRet using exact branch _ _ _ _ stepBranch
    exact ret (e := gccCode[9]) syntaxOk (List.getElem_mem (by decide)) rfl image
      (by change _ = _ + 32#64; at_offset pc) call (rsp_saved retFrame (by decide))
  · let entered := jump init 0x15 false
    let atHead := tick entered 5
    have frame' : Preserves gccScratch m.core atHead :=
      save_write (save_shift saved (show Reg.rdi ∈ gccScratch by decide))
        (show Reg.rax ∈ gccScratch by decide) 1 5
    have stepBranch : Ext.Cond.e.eval init.flags = some false := by
      change Ext.Cond.e.eval shifted.flags = _
      rw [shr_eq]
      simp [z]
    have seg : Loop.Prefix exit (m.core.read .rsp).toNat 4 m ⟨atHead, m.memory⟩ := by
      intro k final tail
      via syntaxOk gccCode 0 0 image pc to shifted using rfl
      via syntaxOk gccCode 1 4 image pc to init using rfl
      via syntaxOk gccCode 2 9 image pc to entered using exact branch _ _ _ _ stepBranch
      via syntaxOk gccCode 3 11 image pc to atHead using rfl
      exact tail
    simp only [z, ite_false] at cnt
    have run := gcc_loop mapped call (s := atHead)
      (by at_offset pc) frame' z
      (by change 1 + (1 + remaining (divided (m.core.read .rdi))) = _
          change _ = 1 + remaining (m.core.read .rdi)
          omega)
    obtain ⟨n, s, bound, saved, value, trace⟩ := complete seg run
    refine ⟨n, s, ?_, saved, value, trace⟩
    change n + 1 ≤ 4 + (3 * (1 + remaining (divided (m.core.read .rdi))) + 1) at bound
    change 1 + remaining (m.core.read .rdi) ≤ 10 at limit
    omega

theorem clang : Correct clangObject clangScratch 51 := by
  intro bias m exit mapped call
  have image := loaded mapped
  have syntaxOk := Loop.check_listing clang_admits
  have pc := mapped.rip
  change m.core.rip = base clangObject bias at pc
  have saved := start_frame clangScratch m.core
  let init := write m.core .rax 1 5
  let flags := cmp init 128
  have limit := len_bound (m.core.read .rdi)
  by_cases small : (m.core.read .rdi).toNat < 128
  · let beforeRet := jump flags 0x24 true
    have retFrame : Preserves clangScratch m.core beforeRet :=
      save_write saved (show Reg.rax ∈ clangScratch by decide) 1 5
    have stepBranch := cmp_lt init small
    have isValue : (beforeRet.read .rax).toNat = length (m.core.read .rdi) := by
      change 1 = 1 + remaining (m.core.read .rdi)
      rw [remaining_step, ite_eq_left ((divided_zero _).2 small)]
    refine ⟨3, beforeRet, by decide, retFrame, result_value isValue, ?_⟩
    via syntaxOk clangCode 0 0 image pc to init using rfl
    via syntaxOk clangCode 1 5 image pc to flags using rfl
    via syntaxOk clangCode 2 12 image pc to beforeRet using exact branch _ _ _ _ stepBranch
    exact ret (e := clangCode[10]) syntaxOk (List.getElem_mem (by decide)) rfl image
      (by change _ = _ + 50#64; at_offset pc) call (rsp_saved retFrame (by decide))
  · let entered := jump flags 0x24 false
    let copied := write entered .rcx (entered.read .rdi) 3
    let atHead := tick copied 15
    have afterInit := save_write saved (show Reg.rax ∈ clangScratch by decide) 1 5
    have frame' : Preserves clangScratch m.core atHead :=
      save_write (s := entered) afterInit (show Reg.rcx ∈ clangScratch by decide) _ 3
    have stepBranch := cmp_ge init small
    have seg : Loop.Prefix exit (m.core.read .rsp).toNat 5 m ⟨atHead, m.memory⟩ := by
      intro k final tail
      via syntaxOk clangCode 0 0 image pc to init using rfl
      via syntaxOk clangCode 1 5 image pc to flags using rfl
      via syntaxOk clangCode 2 12 image pc to entered using exact branch _ _ _ _ stepBranch
      via syntaxOk clangCode 3 14 image pc to copied using rfl
      via syntaxOk clangCode 4 17 image pc to atHead using rfl
      exact tail
    have run := clang_loop mapped call (s := atHead)
      (by at_offset pc)
      frame' rfl small rfl
    obtain ⟨n, s, bound, saved, value, trace⟩ := complete seg run
    refine ⟨n, s, ?_, saved, value, trace⟩
    change n + 1 ≤ 5 + (5 * remaining (m.core.read .rdi) + 1) at bound
    change 1 + remaining (m.core.read .rdi) ≤ 10 at limit
    omega

end Silmaril.Proofs.Elf.Corpus.SqliteVarintLen
