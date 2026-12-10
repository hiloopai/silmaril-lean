module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateCodec
public import Silmaril.Machine.Ghidra.Varint.Codec.Defs
public import Silmaril.Machine.Ghidra.Varint.Codec.Fixture
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.GhidraToVexCore
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.GhidraToVexLength

/-! # General semantic preservation & reflection for `ghidraCodecToVex` and `ghidraCodecPacketsToVex`

Proves for *any* Ghidra `List Codec.Instr` accepted by `ghidraCodecToVex` and *any*
`List CodecBlockPacket` accepted by `ghidraCodecPacketsToVex` that every instruction step
(including little-endian caller RAM `LOAD_RAM` / `STORE_RAM`, ordered memory events, exact
memory faults, AMD64 64/32/8-bit register aliasing, eager/lazy flags, conditional/unconditional
branches, checked `RET` linkage, and multi-step execution) is faithfully preserved and
reflected by the VEX interpreter in `.withMemory` mode.
-/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Codec (Layout State)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.GhidraToVex

/-! ## Additional fast `rfl` op lemmas for Codec -/

private theorem evalOp_mul8 (a b : Nat) : Vex.evalOp "Iop_Mul8" [(8, a), (8, b)] = .ok (8, (a * b) % 256) := rfl
private theorem evalOp_mul32 (a b : Nat) : Vex.evalOp "Iop_Mul32" [(32, a), (32, b)] = .ok (32, (a * b) % Vex.bitMod 32) := rfl
private theorem evalOp_8Sto64 (a : Nat) :
    Vex.evalOp "Iop_8Sto64" [(8, a)] = .ok (64, if a < 128 then a else Vex.bitMod 64 - 256 + a) := rfl
private theorem evalOp_32Sto64 (a : Nat) :
    Vex.evalOp "Iop_32Sto64" [(32, a)] =
      .ok (64, if a < Vex.bitMod 31 then a else Vex.bitMod 64 - Vex.bitMod 32 + a) := rfl

private theorem boolNat_beq1_c {x : Nat} (hx : x < 2) : boolNat (x == 1) = x := by
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl <;> rfl

/-! ## Coupling invariants between `Codec.Regs` / `Codec.Scratch` and `Vex.Guest` / `Emit` -/

/-- Exact relational coupling between Ghidra `Codec.Regs` and VEX `Vex.Guest`. -/
structure CodecGuestRel (r : Codec.Regs) (g : Vex.Guest) : Prop where
  rdi_eq : g.rdi = r.rdi
  rsi_eq : g.rsi = r.rsi
  rsp_eq : g.rsp = r.rsp
  rax_eq : g.rax = r.rax
  rcx_eq : g.rcx = r.rcx
  rdx_eq : g.rdx = r.rdx
  r8_eq  : g.r8  = r.r8
  r9_eq  : g.r9  = r.r9
  rdi_lt : r.rdi < Vex.bitMod 64
  rsi_lt : r.rsi < Vex.bitMod 64
  rsp_lt : r.rsp < Vex.bitMod 64
  rax_lt : r.rax < Vex.bitMod 64
  rcx_lt : r.rcx < Vex.bitMod 64
  rdx_lt : r.rdx < Vex.bitMod 64
  r8_lt  : r.r8  < Vex.bitMod 64
  r9_lt  : r.r9  < Vex.bitMod 64
  cf_lt  : r.cf  < 2
  of_lt  : r.of_ < 2
  sf_lt  : r.sf  < 2
  pf_lt  : r.pf  < 2
  zf_lt  : r.zf  < 2
  ccBounds : CCBounds g
  flags_ok : Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 = .ok
    ⟨r.cf == 1, r.pf == 1, r.zf == 1, r.sf == 1, r.of_ == 1⟩

theorem CodecGuestRel.withRip {r : Codec.Regs} {g : Vex.Guest} (h : CodecGuestRel r g) (pc : Nat) :
    CodecGuestRel r { g with rip := pc } :=
  ⟨h.rdi_eq, h.rsi_eq, h.rsp_eq, h.rax_eq, h.rcx_eq, h.rdx_eq, h.r8_eq, h.r9_eq,
   h.rdi_lt, h.rsi_lt, h.rsp_lt, h.rax_lt, h.rcx_lt, h.rdx_lt, h.r8_lt, h.r9_lt,
   h.cf_lt, h.of_lt, h.sf_lt, h.pf_lt, h.zf_lt, h.ccBounds, h.flags_ok⟩

theorem codecGuestRel_init (entry : Codec.Entry) (l : Layout) (hl : l.valid = true) (x : UInt64) :
    CodecGuestRel (Codec.initial entry l x) (Vex.initialCodec entry l x) := by
  simp only [Layout.valid, Bool.and_eq_true, decide_eq_true_eq] at hl
  have hbm : Vex.bitMod 64 = 2 ^ 64 := rfl
  have hbuf : l.buffer < Vex.bitMod 64 := by rw [hbm]; omega
  have hres : l.result < Vex.bitMod 64 := by rw [hbm]; omega
  have hrsp : l.rsp < Vex.bitMod 64 := by rw [hbm]; omega
  have h0_64 : (0 : Nat) < Vex.bitMod 64 := by decide
  have h0_2 : (0 : Nat) < 2 := by decide
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hbuf, ?_, hrsp, h0_64, h0_64, h0_64, h0_64, h0_64,
    h0_2, h0_2, h0_2, h0_2, h0_2, ⟨h0_64, h0_64, h0_64, h0_64⟩,
    show Vex.evalFlags 0 0 0 = .ok ⟨false, false, false, false, false⟩ from rfl⟩
  cases entry with
  | put | helper => exact x.toBitVec.isLt
  | get => exact hres

/-- Per-offset temporary-map coupling predicate between `Codec.Scratch` and `GhidraToVex.Emit`. -/
@[expose] def TempsRelCodec (sc : Codec.Scratch) (e : Emit) (env : Vex.TempEnv) (off : Nat) : Prop :=
  match sc.temps.find? (·.1 == off), e.tempMap.find? (·.1 == off) with
  | none, none => True
  | some (_, n, v), some (_, n', tid, isB) =>
    n' = n ∧ (n = 1 ∨ n = 4 ∨ n = 8) ∧ v < Vex.bitMod (8 * n) ∧
    Vex.lookupTemp env tid = .ok (8 * n, v) ∧ (isB = true → v < 2)
  | _, _ => False

/-- Per-instruction simulation invariant coupling `Codec.Scratch` and `GhidraToVex.Emit`
with caller memory state `s0 ↦ s`. -/
structure CodecEmitRel (l : Layout) (types : List Nat) (sc : Codec.Scratch) (e : Emit)
    (g0 g : Vex.Guest) (env : Vex.TempEnv) (s0 s : State) : Prop where
  run : EmitRun .withMemory l types e g0 g env s0 s
  rdi_eq : g.rdi = sc.regs.rdi
  rsi_eq : g.rsi = sc.regs.rsi
  rsp_eq : g.rsp = sc.regs.rsp
  rax_eq : g.rax = sc.regs.rax
  rcx_eq : g.rcx = sc.regs.rcx
  rdx_eq : g.rdx = sc.regs.rdx
  r8_eq  : g.r8  = sc.regs.r8
  r9_eq  : g.r9  = sc.regs.r9
  rdi_lt : sc.regs.rdi < Vex.bitMod 64
  rsi_lt : sc.regs.rsi < Vex.bitMod 64
  rsp_lt : sc.regs.rsp < Vex.bitMod 64
  rax_lt : sc.regs.rax < Vex.bitMod 64
  rcx_lt : sc.regs.rcx < Vex.bitMod 64
  rdx_lt : sc.regs.rdx < Vex.bitMod 64
  r8_lt  : sc.regs.r8  < Vex.bitMod 64
  r9_lt  : sc.regs.r9  < Vex.bitMod 64
  cf_lt  : sc.regs.cf  < 2
  of_lt  : sc.regs.of_ < 2
  sf_lt  : sc.regs.sf  < 2
  pf_lt  : sc.regs.pf  < 2
  zf_lt  : sc.regs.zf  < 2
  ccBounds : CCBounds g
  flagsClean : e.flagsDirty = false →
    Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 = .ok
      ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩
  flagsDirty : e.flagsDirty = true →
    Vex.lookupTemp env e.curCF = .ok (8, sc.regs.cf) ∧
    Vex.lookupTemp env e.curPF = .ok (8, sc.regs.pf) ∧
    Vex.lookupTemp env e.curZF = .ok (8, sc.regs.zf) ∧
    Vex.lookupTemp env e.curSF = .ok (8, sc.regs.sf) ∧
    Vex.lookupTemp env e.curOF = .ok (8, sc.regs.of_)
  tempsRel : ∀ off, TempsRelCodec sc e env off

theorem CodecEmitRel.extEnv {l : Layout} {types : List Nat} {sc : Codec.Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env env' : Vex.TempEnv} {s0 s s' : State}
    (h : CodecEmitRel l types sc e g0 g env s0 s)
    (hr' : EmitRun .withMemory l types e' g0 g env' s0 s')
    (hext : EnvExtends e env env')
    (htmap : e'.tempMap = e.tempMap)
    (hfd : e'.flagsDirty = e.flagsDirty)
    (hcf : e'.curCF = e.curCF) (hpf : e'.curPF = e.curPF)
    (hzf : e'.curZF = e.curZF) (hsf : e'.curSF = e.curSF) (hof : e'.curOF = e.curOF) :
    CodecEmitRel l types sc e' g0 g env' s0 s' := by
  refine ⟨hr', h.rdi_eq, h.rsi_eq, h.rsp_eq, h.rax_eq, h.rcx_eq, h.rdx_eq, h.r8_eq, h.r9_eq,
    h.rdi_lt, h.rsi_lt, h.rsp_lt, h.rax_lt, h.rcx_lt, h.rdx_lt, h.r8_lt, h.r9_lt,
    h.cf_lt, h.of_lt, h.sf_lt, h.pf_lt, h.zf_lt, h.ccBounds,
    fun hc => h.flagsClean (hfd ▸ hc), ?_, ?_⟩
  · intro hd
    obtain ⟨c1, c2, c3, c4, c5⟩ := h.flagsDirty (hfd ▸ hd)
    rw [hcf, hpf, hzf, hsf, hof]
    exact ⟨hext.preserve h.run c1, hext.preserve h.run c2, hext.preserve h.run c3,
      hext.preserve h.run c4, hext.preserve h.run c5⟩
  · intro off
    unfold TempsRelCodec
    rw [htmap]
    have ht := h.tempsRel off
    unfold TempsRelCodec at ht
    cases h1 : sc.temps.find? (·.1 == off) with
    | none =>
      cases h2 : e.tempMap.find? (·.1 == off) with
      | none => trivial
      | some _ => simp [h1, h2] at ht
    | some _ =>
      cases h2 : e.tempMap.find? (·.1 == off) with
      | none => simp [h1, h2] at ht
      | some _ =>
        simp only [h1, h2] at ht ⊢
        rcases ht with ⟨hn, hnw, hv, hl, hb⟩
        exact ⟨hn, hnw, hv, hext.preserve h.run hl, hb⟩

/-! ## Prefix and metadata lemmas for Codec emitter -/

theorem readCodecVarnode_prefix {e e' : Emit} {v : Codec.Varnode} {bits tid : Nat} {isB : Bool}
    (h : readCodecVarnode e v = .ok (bits, tid, isB, e')) :
    e.types <+: e'.types := by
  cases v with
  | RAX | AL | RCX | CL | RDX | DL | RDI | RSI | SIL | R8 | R8B | R9 | RSP =>
    cases h; simp
  | EAX | ECX | EDX | ESI | R8D | R9D =>
    cases h; simp [List.append_assoc]
  | RIP => cases h
  | CF | PF | ZF | SF | OF =>
    dsimp only [readCodecVarnode, Emit.readFlag] at h
    split at h <;> cases h
    · exact List.prefix_refl _
    · rw [readArchFlag_types]; simp
  | k n val =>
    unfold readCodecVarnode at h
    simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
    cases hb : bytesToBits n with
    | error _ => simp [hb] at h
    | ok b =>
      simp only [hb] at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, _, rfl⟩; simp [Emit.freshTmp]
      · cases h
  | u off n =>
    unfold readCodecVarnode at h
    simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
    cases hb : bytesToBits n with
    | error _ => simp [hb] at h
    | ok b =>
      simp only [hb] at h
      cases hf : e.tempMap.find? (·.1 == off) with
      | none => simp [hf] at h
      | some entry =>
        rcases entry with ⟨_, sz, tid0, isB0⟩
        simp only [hf] at h
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, _, rfl⟩; exact List.prefix_refl _
        · cases h

theorem writeCodecVarnode_prefix {e e' : Emit} {dst : Codec.Varnode} {bits tid : Nat} {isB : Bool}
    (h : writeCodecVarnode e dst bits tid isB = .ok e') :
    e.types <+: e'.types := by
  unfold writeCodecVarnode at h
  cases dst with
  | RAX | RCX | RDX | RDI | RSI | R8 | R9 =>
    dsimp only at h; split at h
    · cases h; simp [Emit.putStmt]
    · cases h
  | EAX | ECX | EDX | ESI | R8D | R9D =>
    dsimp only at h; split at h
    · cases h; exact putLow32_prefix e _ _
    · cases h
  | CF | PF | ZF | SF | OF =>
    dsimp only at h; split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ensureFlagsLoaded_prefix e
  | u off n =>
    dsimp only at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases hb : bytesToBits n with
      | error _ => simp [hb] at h
      | ok eb =>
        simp only [hb] at h; split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact List.prefix_refl _
        · cases h
    · cases h
  | k _ _ | AL | CL | DL | SIL | R8B | RSP | RIP => cases h

theorem emitCodecUnary_prefix {e e' : Emit} {op : Codec.Unary} {dst a : Codec.Varnode}
    (h : emitCodecUnary e op dst a = .ok e') :
    e.types <+: e'.types := by
  unfold emitCodecUnary at h
  simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases hdb : bytesToBits dst.size with
    | error _ => simp [hdb] at h
    | ok db =>
      simp only [hdb] at h
      cases hr : readCodecVarnode e a with
      | error _ => simp [hr] at h
      | ok ra =>
        rcases ra with ⟨aBits, aTmp, aBool, e1⟩
        simp only [hr] at h
        have hp1 := readCodecVarnode_prefix hr
        cases op with
        | COPY =>
          simp only [pure, Except.pure] at h
          exact List.IsPrefix.trans hp1 (writeCodecVarnode_prefix h)
        | INT_ZEXT =>
          dsimp only at h
          split at h
          all_goals first | cases h | (simp only [pure, Except.pure] at h; exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeCodecVarnode_prefix h)))
        | INT_SEXT =>
          dsimp only at h
          split at h
          all_goals first | cases h | (simp only [pure, Except.pure] at h; exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeCodecVarnode_prefix h)))
        | BOOL_NEGATE =>
          simp only [pure, Except.pure] at h
          exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (by simp [Emit.freshTmp, List.append_assoc]) (writeCodecVarnode_prefix h))
        | POPCOUNT =>
          dsimp only at h
          cases hpc : e1.swarPopcount aBits aTmp with
          | error _ => simp [hpc] at h
          | ok p =>
            rcases p with ⟨resT, e2⟩
            simp only [hpc, pure, Except.pure] at h
            exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (swarPopcount_prefix hpc) (writeCodecVarnode_prefix h))
  · cases h

theorem emitCodecBinary_prefix {e e' : Emit} {op : Codec.Binary} {dst a b : Codec.Varnode}
    (h : emitCodecBinary e op dst a b = .ok e') :
    e.types <+: e'.types := by
  unfold emitCodecBinary at h
  simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases hdb : bytesToBits dst.size with
    | error _ => simp [hdb] at h
    | ok db =>
      simp only [hdb] at h
      cases hra : readCodecVarnode e a with
      | error _ => simp [hra] at h
      | ok ra =>
        rcases ra with ⟨aBits, aTmp, aBool, e1⟩
        simp only [hra] at h
        cases hrb : readCodecVarnode e1 b with
        | error _ => simp [hrb] at h
        | ok rb =>
          rcases rb with ⟨bBits, bTmp, bBool, e2⟩
          simp only [hrb] at h
          have hp12 := List.IsPrefix.trans (readCodecVarnode_prefix hra) (readCodecVarnode_prefix hrb)
          cases op with
          | INT_ADD | INT_SUB | INT_MULT | INT_AND | INT_OR | INT_XOR =>
            dsimp only at h; split at h
            · cases h
            · simp only [pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeCodecVarnode_prefix h))
          | INT_RIGHT | INT_LEFT =>
            dsimp only at h; split at h
            · cases h
            · rename_i p hsh
              simp only [pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitShift_prefix hsh) (writeCodecVarnode_prefix h))
          | INT_EQUAL | INT_NOTEQUAL | INT_LESS | INT_SLESS =>
            dsimp only at h; split at h
            · cases h
            · rename_i p hcm
              simp only [pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitCmp_prefix hcm) (writeCodecVarnode_prefix h))
          | INT_CARRY =>
            dsimp only at h
            cases hca : e2.emitCarry aBits aTmp bTmp with
            | error _ => simp [hca] at h
            | ok p =>
              simp only [hca, pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitCarry_prefix hca) (writeCodecVarnode_prefix h))
          | INT_SCARRY =>
            dsimp only at h
            cases hsc : e2.emitSCarry aBits aTmp bTmp with
            | error _ => simp [hsc] at h
            | ok p =>
              simp only [hsc, pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitSCarry_prefix hsc) (writeCodecVarnode_prefix h))
          | INT_SBORROW =>
            dsimp only at h
            cases hsb : e2.emitSBorrow aBits aTmp bTmp with
            | error _ => simp [hsb] at h
            | ok p =>
              simp only [hsb, pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitSBorrow_prefix hsb) (writeCodecVarnode_prefix h))
          | BOOL_OR =>
            simp only [pure, Except.pure] at h
            exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (by simp [Emit.freshTmp, List.append_assoc]) (writeCodecVarnode_prefix h))
  · cases h

theorem emitCodecOps_prefix {ft nextTarget : Nat} {ops : List Codec.Op} {e e' : Emit}
    (h : emitCodecOps ft ops e = .ok (e', nextTarget)) :
    e.types <+: e'.types := by
  induction ops generalizing e with
  | nil => cases h; exact flushFlags_prefix e
  | cons op rest ih =>
    cases op with
    | unary uop dst a =>
      unfold emitCodecOps at h; simp only [Except.bind, bind] at h
      cases hu : emitCodecUnary e uop dst a with
      | error _ => simp [hu] at h
      | ok e1 => simp only [hu] at h; exact List.IsPrefix.trans (emitCodecUnary_prefix hu) (ih h)
    | binary bop dst a b =>
      unfold emitCodecOps at h; simp only [Except.bind, bind] at h
      cases hb : emitCodecBinary e bop dst a b with
      | error _ => simp [hb] at h
      | ok e1 => simp only [hb] at h; exact List.IsPrefix.trans (emitCodecBinary_prefix hb) (ih h)
    | LOAD_RAM dst addr =>
      unfold emitCodecOps at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
      split at h
      · cases hr : readCodecVarnode e addr with
        | error _ => simp [hr] at h
        | ok ra =>
          rcases ra with ⟨aBits, aTmp, _, e1⟩; simp only [hr] at h
          split at h
          · cases hw : writeCodecVarnode (e1.freshTmp 8 (.load .le 8 (.tmp aTmp))).2 dst 8 (e1.freshTmp 8 (.load .le 8 (.tmp aTmp))).1 false with
            | error _ => simp [hw] at h
            | ok e3 =>
              simp only [hw] at h
              exact List.IsPrefix.trans (readCodecVarnode_prefix hr)
                (List.IsPrefix.trans (by simp [Emit.freshTmp]) (List.IsPrefix.trans (writeCodecVarnode_prefix hw) (ih h)))
          · cases h
      · cases h
    | STORE_RAM addr src =>
      unfold emitCodecOps at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
      split at h
      · split at h
        · cases hra : readCodecVarnode e addr with
          | error _ => simp [hra] at h
          | ok ra =>
            rcases ra with ⟨aBits, aTmp, _, e1⟩; simp only [hra] at h
            split at h
            · cases hrs : readCodecVarnode e1 src with
              | error _ => simp [hrs] at h
              | ok rs =>
                rcases rs with ⟨_, sTmp, _, e2⟩; simp only [hrs] at h
                exact List.IsPrefix.trans (readCodecVarnode_prefix hra)
                  (List.IsPrefix.trans (readCodecVarnode_prefix hrs) (by simpa [Emit.addStmt] using ih h))
            · cases h
        · cases h
      · cases h
    | CBRANCH target cond =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
        unfold emitCodecOps at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · split at h
          · cases hr : readCodecVarnode e cond with
            | error _ => simp [hr] at h
            | ok rc =>
              rcases rc with ⟨_, cTmp, _, e1⟩
              simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact List.IsPrefix.trans (readCodecVarnode_prefix hr)
                (List.IsPrefix.trans (flushFlags_prefix e1) (by simp [Emit.freshTmp, Emit.addStmt]))
          · cases h
        · cases h
    | BRANCH target =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
        unfold emitCodecOps at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩; exact flushFlags_prefix e
        · cases h
    | RETURN _ => cases h

/-! ## Step lemmas for memory (`LOAD_RAM` and `STORE_RAM`) -/

private theorem load_byte_lt256 {l : Layout} {s s' : State} {addr v : Nat}
    (h : Codec.load l s addr = .ok (v, s')) : v < 256 := by
  unfold Codec.load at h
  cases hr : Codec.region l s .load addr 1 with
  | error _ => simp [hr, Except.bind, bind] at h
  | ok _ =>
    simp only [hr, Except.bind, bind] at h
    cases hb : (s.bytes[addr - s.base]?).join with
    | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at h
    | some b =>
      simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact b.toNat_lt

private theorem freshTmp_load8_ok {l : Layout} {types : List Nat} {e : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s s' : State} {aTmp addr v : Nat}
    (hr : EmitRun .withMemory l types e g0 g env s0 s)
    (hpref : (e.freshTmp 8 (.load .le 8 (.tmp aTmp))).2.types <+: types)
    (hlu : Vex.lookupTemp env aTmp = .ok (64, addr))
    (hld : Codec.load l s addr = .ok (v, s')) :
    ∃ env', EmitRun .withMemory l types (e.freshTmp 8 (.load .le 8 (.tmp aTmp))).2 g0 g env' s0 s' ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' (e.freshTmp 8 (.load .le 8 (.tmp aTmp))).1 = .ok (8, v) := by
  have heval : Vex.evalExpr .withMemory l g env s (.load .le 8 (.tmp aTmp)) = .ok (8, v, s') := by
    simp [Vex.evalExpr, hlu, hld, Except.bind, bind, pure, Except.pure]
  exact freshTmp_step hr hpref rfl (load_byte_lt256 hld) heval

private theorem freshTmp_load8_err {l : Layout} {types : List Nat} {e : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State} {aTmp addr : Nat}
    {rest : List Vex.Raw.Stmt} {f : Codec.Fault}
    (hr : EmitRun .withMemory l types e g0 g env s0 s)
    (hpref : (e.freshTmp 8 (.load .le 8 (.tmp aTmp))).2.types <+: types)
    (hlu : Vex.lookupTemp env aTmp = .ok (64, addr))
    (hld : Codec.load l s addr = .error f) :
    Vex.execStmts .withMemory l types (e.stmts ++ .wrTmp e.types.length (.load .le 8 (.tmp aTmp)) :: rest) g0 [] s0 =
      .error (.mem f) := by
  rw [execStmts_append hr.noExit hr.execOk]
  have hget : types[e.types.length]? = some 8 := getElem?_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
  have hfresh : (env.find? (·.1 == e.types.length)).isSome = false :=
    find?_none_of_lt (fun id w v hm => (hr.envOk id w v hm).1)
  have heval : Vex.evalExpr .withMemory l g env s (.load .le 8 (.tmp aTmp)) = .error (.mem f) := by
    simp [Vex.evalExpr, hlu, hld, Except.bind, bind, pure, Except.pure]
  simp [Vex.execStmts, hget, Vex.validWidth, hfresh, heval, Except.bind, bind]

private theorem storeStmt_ok {l : Layout} {types : List Nat} {e : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s s' : State} {aTmp sTmp addr sw sv : Nat}
    (hr : EmitRun .withMemory l types e g0 g env s0 s)
    (hluA : Vex.lookupTemp env aTmp = .ok (64, addr))
    (hluS : Vex.lookupTemp env sTmp = .ok (sw, sv))
    (hsw : sw = 8 ∨ sw = 64)
    (hst : Codec.store l s addr (sw / 8) sv = .ok s') :
    EmitRun .withMemory l types (e.addStmt (.store .le (.tmp aTmp) (.tmp sTmp))) g0 g env s0 s' := by
  have hne : (e.stmts ++ [Vex.Raw.Stmt.store .le (.tmp aTmp) (.tmp sTmp)]).all (fun st => !isExitStmt st) = true :=
    list_all_append hr.noExit rfl
  refine ⟨hr.typesPrefix, hne, ?_, hr.envOk⟩
  simp only [Emit.addStmt]
  rw [execStmts_append hr.noExit hr.execOk]
  simp [Vex.execStmts, Vex.evalExpr, hluA, hluS, hsw, hst, Except.bind, bind, pure, Except.pure]

private theorem storeStmt_err {l : Layout} {types : List Nat} {e : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State} {aTmp sTmp addr sw sv : Nat}
    {rest : List Vex.Raw.Stmt} {f : Codec.Fault}
    (hr : EmitRun .withMemory l types e g0 g env s0 s)
    (hluA : Vex.lookupTemp env aTmp = .ok (64, addr))
    (hluS : Vex.lookupTemp env sTmp = .ok (sw, sv))
    (hsw : sw = 8 ∨ sw = 64)
    (hst : Codec.store l s addr (sw / 8) sv = .error f) :
    Vex.execStmts .withMemory l types (e.stmts ++ .store .le (.tmp aTmp) (.tmp sTmp) :: rest) g0 [] s0 =
      .error (.mem f) := by
  rw [execStmts_append hr.noExit hr.execOk]
  simp [Vex.execStmts, Vex.evalExpr, hluA, hluS, hsw, hst, Except.bind, bind, pure, Except.pure]

private theorem emit_stmts_prefix_of_readCodecVarnode {e e' : Emit} {v : Codec.Varnode}
    {bits tid : Nat} {isB : Bool} (h : readCodecVarnode e v = .ok (bits, tid, isB, e')) :
    e.stmts <+: e'.stmts := by
  cases v with
  | RAX | AL | RCX | CL | RDX | DL | RDI | RSI | SIL | R8 | R8B | R9 | RSP =>
    cases h; simp
  | EAX | ECX | EDX | ESI | R8D | R9D =>
    cases h; simp [List.append_assoc]
  | RIP => cases h
  | CF | PF | ZF | SF | OF =>
    dsimp only [readCodecVarnode, Emit.readFlag] at h
    split at h <;> cases h
    · exact List.prefix_refl _
    · simp [Emit.readArchFlag, Emit.freshTmp, List.append_assoc]
  | k n val =>
    unfold readCodecVarnode at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
    cases hb : bytesToBits n with
    | error _ => simp [hb] at h
    | ok b =>
      simp only [hb] at h; split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, _, rfl⟩; simp [Emit.freshTmp]
      · cases h
  | u off n =>
    unfold readCodecVarnode at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
    cases hb : bytesToBits n with
    | error _ => simp [hb] at h
    | ok b =>
      simp only [hb] at h
      cases hf : e.tempMap.find? (·.1 == off) with
      | none => simp [hf] at h
      | some entry =>
        rcases entry with ⟨_, sz, _, _⟩; simp only [hf] at h
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, _, rfl⟩; exact List.prefix_refl _
        · cases h

private theorem emit_stmts_prefix_of_writeCodecVarnode {e e' : Emit} {dst : Codec.Varnode}
    {bits tid : Nat} {isB : Bool} (h : writeCodecVarnode e dst bits tid isB = .ok e') :
    e.stmts <+: e'.stmts := by
  unfold writeCodecVarnode at h
  cases dst with
  | RAX | RCX | RDX | RDI | RSI | R8 | R9 =>
    dsimp only at h; split at h
    · cases h; simp [Emit.putStmt]
    · cases h
  | EAX | ECX | EDX | ESI | R8D | R9D =>
    dsimp only at h; split at h
    · cases h; simp [Emit.putLow32, Emit.freshTmp, Emit.putStmt, List.append_assoc]
    · cases h
  | CF | PF | ZF | SF | OF =>
    dsimp only at h; split at h
    · cases h
    · split at h
      · cases h
      · cases h
        unfold Emit.ensureFlagsLoaded
        split
        · exact List.prefix_refl _
        · simp [Emit.readArchFlag, Emit.freshTmp, List.append_assoc]
  | u off n =>
    dsimp only at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases hb : bytesToBits n with
      | error _ => simp [hb] at h
      | ok _ =>
        simp only [hb] at h; split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact List.prefix_refl _
        · cases h
    · cases h
  | k _ _ | AL | CL | DL | SIL | R8B | RSP | RIP => cases h

private theorem emit_stmts_prefix_of_swarPopcount {e e' : Emit} {inBits tmpId outId : Nat}
    (h : e.swarPopcount inBits tmpId = .ok (outId, e')) : e.stmts <+: e'.stmts := by
  unfold Emit.swarPopcount at h
  split at h
  · cases h; simp [List.append_assoc]
  · cases h; simp [List.append_assoc]
  · cases h; simp [List.append_assoc]
  · cases h

private theorem emit_stmts_prefix_of_emitShift {e e' : Emit} {p : String} {aBits aTmp bBits bTmp outId : Nat}
    (h : e.emitShift p aBits aTmp bBits bTmp = .ok (outId, e')) : e.stmts <+: e'.stmts := by
  unfold Emit.emitShift at h
  simp only [Except.bind, bind] at h
  cases hop : opForWidth p aBits with
  | error _ => simp [hop] at h
  | ok _ =>
    simp only [hop] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rcases h with ⟨_, rfl⟩; simp [Emit.freshTmp, List.append_assoc]
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rcases h with ⟨_, rfl⟩; simp [Emit.freshTmp, List.append_assoc]
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rcases h with ⟨_, rfl⟩; simp [Emit.freshTmp, List.append_assoc]
    · cases h

private theorem emit_stmts_prefix_of_emitCmp {e e' : Emit} {kind : String} {bits aTmp bTmp outId : Nat}
    (h : e.emitCmp kind bits aTmp bTmp = .ok (outId, e')) : e.stmts <+: e'.stmts := by
  unfold Emit.emitCmp at h
  split at h <;> (cases h; try simp [List.append_assoc])

private theorem emit_stmts_prefix_of_emitCarry {e e' : Emit} {bits aTmp bTmp outId : Nat}
    (h : e.emitCarry bits aTmp bTmp = .ok (outId, e')) : e.stmts <+: e'.stmts := by
  unfold Emit.emitCarry at h; simp only [Except.bind, bind] at h
  cases hop : opForWidth "Iop_Add" bits with
  | error _ => simp [hop] at h
  | ok _ =>
    simp only [hop] at h
    exact List.IsPrefix.trans (by simp [Emit.freshTmp]) (emit_stmts_prefix_of_emitCmp h)

private theorem emit_stmts_prefix_of_emitSCarry {e e' : Emit} {bits aTmp bTmp outId : Nat}
    (h : e.emitSCarry bits aTmp bTmp = .ok (outId, e')) : e.stmts <+: e'.stmts := by
  unfold Emit.emitSCarry at h; simp only [Except.bind, bind] at h
  cases h1 : opForWidth "Iop_Add" bits with
  | error _ => simp [h1] at h
  | ok _ =>
    simp only [h1] at h
    cases h2 : opForWidth "Iop_Xor" bits with
    | error _ => simp [h2] at h
    | ok _ =>
      simp only [h2] at h
      cases h3 : opForWidth "Iop_And" bits with
      | error _ => simp [h3] at h
      | ok _ =>
        simp only [h3] at h
        cases h4 : opForWidth "Iop_Shr" bits with
        | error _ => simp [h4] at h
        | ok _ =>
          simp only [h4] at h
          split at h
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            rcases h with ⟨_, rfl⟩; simp [Emit.freshTmp, List.append_assoc]
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            rcases h with ⟨_, rfl⟩; simp [Emit.freshTmp, List.append_assoc]
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            rcases h with ⟨_, rfl⟩; simp [Emit.freshTmp, List.append_assoc]
          · cases h

private theorem emit_stmts_prefix_of_emitSBorrow {e e' : Emit} {bits aTmp bTmp outId : Nat}
    (h : e.emitSBorrow bits aTmp bTmp = .ok (outId, e')) : e.stmts <+: e'.stmts := by
  unfold Emit.emitSBorrow at h; simp only [Except.bind, bind] at h
  cases h1 : opForWidth "Iop_Sub" bits with
  | error _ => simp [h1] at h
  | ok _ =>
    simp only [h1] at h
    cases h2 : opForWidth "Iop_Xor" bits with
    | error _ => simp [h2] at h
    | ok _ =>
      simp only [h2] at h
      cases h3 : opForWidth "Iop_And" bits with
      | error _ => simp [h3] at h
      | ok _ =>
        simp only [h3] at h
        cases h4 : opForWidth "Iop_Shr" bits with
        | error _ => simp [h4] at h
        | ok _ =>
          simp only [h4] at h
          split at h
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            rcases h with ⟨_, rfl⟩; simp [Emit.freshTmp, List.append_assoc]
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            rcases h with ⟨_, rfl⟩; simp [Emit.freshTmp, List.append_assoc]
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            rcases h with ⟨_, rfl⟩; simp [Emit.freshTmp, List.append_assoc]
          · cases h

private theorem emit_stmts_prefix_of_flushFlags (e : Emit) : e.stmts <+: e.flushFlags.stmts := by
  unfold Emit.flushFlags
  split
  · exact List.prefix_refl _
  · simp [Emit.packFlagBit, Emit.freshTmp, Emit.putStmt, List.append_assoc]

private theorem emit_stmts_prefix_of_emitCodecUnary {e e' : Emit} {op : Codec.Unary} {dst a : Codec.Varnode}
    (h : emitCodecUnary e op dst a = .ok e') : e.stmts <+: e'.stmts := by
  unfold emitCodecUnary at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases hdb : bytesToBits dst.size with
    | error _ => simp [hdb] at h
    | ok _ =>
      simp only [hdb] at h
      cases hr : readCodecVarnode e a with
      | error _ => simp [hr] at h
      | ok ra =>
        rcases ra with ⟨aBits, aTmp, _, e1⟩; simp only [hr] at h
        have hp1 := emit_stmts_prefix_of_readCodecVarnode hr
        cases op with
        | COPY =>
          simp only [pure, Except.pure] at h
          exact List.IsPrefix.trans hp1 (emit_stmts_prefix_of_writeCodecVarnode h)
        | INT_ZEXT =>
          dsimp only at h
          split at h
          all_goals first | cases h | (simp only [pure, Except.pure] at h; exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (emit_stmts_prefix_of_writeCodecVarnode h)))
        | INT_SEXT =>
          dsimp only at h
          split at h
          all_goals first | cases h | (simp only [pure, Except.pure] at h; exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (emit_stmts_prefix_of_writeCodecVarnode h)))
        | BOOL_NEGATE =>
          simp only [pure, Except.pure] at h
          exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (by simp [Emit.freshTmp, List.append_assoc]) (emit_stmts_prefix_of_writeCodecVarnode h))
        | POPCOUNT =>
          dsimp only at h
          cases hpc : e1.swarPopcount aBits aTmp with
          | error _ => simp [hpc] at h
          | ok p =>
            simp only [hpc, pure, Except.pure] at h
            exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (emit_stmts_prefix_of_swarPopcount hpc) (emit_stmts_prefix_of_writeCodecVarnode h))
  · cases h

private theorem emit_stmts_prefix_of_emitCodecBinary {e e' : Emit} {op : Codec.Binary} {dst a b : Codec.Varnode}
    (h : emitCodecBinary e op dst a b = .ok e') : e.stmts <+: e'.stmts := by
  unfold emitCodecBinary at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases hdb : bytesToBits dst.size with
    | error _ => simp [hdb] at h
    | ok _ =>
      simp only [hdb] at h
      cases hra : readCodecVarnode e a with
      | error _ => simp [hra] at h
      | ok ra =>
        rcases ra with ⟨aBits, aTmp, _, e1⟩; simp only [hra] at h
        cases hrb : readCodecVarnode e1 b with
        | error _ => simp [hrb] at h
        | ok rb =>
          rcases rb with ⟨bBits, bTmp, _, e2⟩; simp only [hrb] at h
          have hp12 := List.IsPrefix.trans (emit_stmts_prefix_of_readCodecVarnode hra) (emit_stmts_prefix_of_readCodecVarnode hrb)
          cases op with
          | INT_ADD | INT_SUB | INT_MULT | INT_AND | INT_OR | INT_XOR =>
            dsimp only at h; split at h
            · cases h
            · simp only [pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (emit_stmts_prefix_of_writeCodecVarnode h))
          | INT_RIGHT | INT_LEFT =>
            dsimp only at h; split at h
            · cases h
            · rename_i p hsh
              simp only [pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emit_stmts_prefix_of_emitShift hsh) (emit_stmts_prefix_of_writeCodecVarnode h))
          | INT_EQUAL | INT_NOTEQUAL | INT_LESS | INT_SLESS =>
            dsimp only at h; split at h
            · cases h
            · rename_i p hcm
              simp only [pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emit_stmts_prefix_of_emitCmp hcm) (emit_stmts_prefix_of_writeCodecVarnode h))
          | INT_CARRY =>
            dsimp only at h
            cases hca : e2.emitCarry aBits aTmp bTmp with
            | error _ => simp [hca] at h
            | ok _ =>
              simp only [hca, pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emit_stmts_prefix_of_emitCarry hca) (emit_stmts_prefix_of_writeCodecVarnode h))
          | INT_SCARRY =>
            dsimp only at h
            cases hsc : e2.emitSCarry aBits aTmp bTmp with
            | error _ => simp [hsc] at h
            | ok _ =>
              simp only [hsc, pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emit_stmts_prefix_of_emitSCarry hsc) (emit_stmts_prefix_of_writeCodecVarnode h))
          | INT_SBORROW =>
            dsimp only at h
            cases hsb : e2.emitSBorrow aBits aTmp bTmp with
            | error _ => simp [hsb] at h
            | ok _ =>
              simp only [hsb, pure, Except.pure] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emit_stmts_prefix_of_emitSBorrow hsb) (emit_stmts_prefix_of_writeCodecVarnode h))
          | BOOL_OR =>
            simp only [pure, Except.pure] at h
            exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (by simp [Emit.freshTmp, List.append_assoc]) (emit_stmts_prefix_of_writeCodecVarnode h))
  · cases h

private theorem emit_stmts_prefix_of_emitCodecOps {ft nextTarget : Nat} {ops : List Codec.Op} {e e' : Emit}
    (h : emitCodecOps ft ops e = .ok (e', nextTarget)) : e.stmts <+: e'.stmts := by
  induction ops generalizing e with
  | nil => cases h; exact emit_stmts_prefix_of_flushFlags e
  | cons op rest ih =>
    cases op with
    | unary uop dst a =>
      unfold emitCodecOps at h; simp only [Except.bind, bind] at h
      cases hu : emitCodecUnary e uop dst a with
      | error _ => simp [hu] at h
      | ok e1 => simp only [hu] at h; exact List.IsPrefix.trans (emit_stmts_prefix_of_emitCodecUnary hu) (ih h)
    | binary bop dst a b =>
      unfold emitCodecOps at h; simp only [Except.bind, bind] at h
      cases hb : emitCodecBinary e bop dst a b with
      | error _ => simp [hb] at h
      | ok e1 => simp only [hb] at h; exact List.IsPrefix.trans (emit_stmts_prefix_of_emitCodecBinary hb) (ih h)
    | LOAD_RAM dst addr =>
      unfold emitCodecOps at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
      split at h
      · cases hr : readCodecVarnode e addr with
        | error _ => simp [hr] at h
        | ok ra =>
          rcases ra with ⟨aBits, aTmp, _, e1⟩; simp only [hr] at h
          split at h
          · cases hw : writeCodecVarnode (e1.freshTmp 8 (.load .le 8 (.tmp aTmp))).2 dst 8 (e1.freshTmp 8 (.load .le 8 (.tmp aTmp))).1 false with
            | error _ => simp [hw] at h
            | ok e3 =>
              simp only [hw] at h
              exact List.IsPrefix.trans (emit_stmts_prefix_of_readCodecVarnode hr)
                (List.IsPrefix.trans (by simp [Emit.freshTmp]) (List.IsPrefix.trans (emit_stmts_prefix_of_writeCodecVarnode hw) (ih h)))
          · cases h
      · cases h
    | STORE_RAM addr src =>
      unfold emitCodecOps at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
      split at h
      · split at h
        · cases hra : readCodecVarnode e addr with
          | error _ => simp [hra] at h
          | ok ra =>
            rcases ra with ⟨_, _, _, e1⟩; simp only [hra] at h
            split at h
            · cases hrs : readCodecVarnode e1 src with
              | error _ => simp [hrs] at h
              | ok rs =>
                rcases rs with ⟨_, _, _, e2⟩; simp only [hrs] at h
                exact List.IsPrefix.trans (emit_stmts_prefix_of_readCodecVarnode hra)
                  (List.IsPrefix.trans (emit_stmts_prefix_of_readCodecVarnode hrs)
                    (List.IsPrefix.trans (by simp [Emit.addStmt]) (ih h)))
            · cases h
        · cases h
      · cases h
    | CBRANCH target cond =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
        unfold emitCodecOps at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · split at h
          · cases hr : readCodecVarnode e cond with
            | error _ => simp [hr] at h
            | ok rc =>
              rcases rc with ⟨_, _, _, e1⟩
              simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact List.IsPrefix.trans (emit_stmts_prefix_of_readCodecVarnode hr)
                (List.IsPrefix.trans (emit_stmts_prefix_of_flushFlags e1) (by simp [Emit.freshTmp, Emit.addStmt, List.append_assoc]))
          · cases h
        · cases h
    | BRANCH target =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
        unfold emitCodecOps at h; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩; exact emit_stmts_prefix_of_flushFlags e
        · cases h
    | RETURN _ => cases h

/-! ## Varnode read & write simulation -/

private theorem readCodecFlag_sim {l : Layout} {types : List Nat} {sc : Codec.Scratch} {e : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State} {cond : Nat}
    {sel : Emit → Nat} {flagVal : Nat}
    (hrel : CodecEmitRel l types sc e g0 g env s0 s)
    (hpref : (e.readFlag cond sel).2.types <+: types)
    (hcond : cond < Vex.bitMod 64)
    (hflt : flagVal < 2)
    (hcondOk : Vex.evalCondCode cond
        ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩ =
      .ok (flagVal == 1))
    (hdirty : e.flagsDirty = true → Vex.lookupTemp env (sel e) = .ok (8, flagVal)) :
    ∃ env',
      CodecEmitRel l types sc (e.readFlag cond sel).2 g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' (e.readFlag cond sel).1 = .ok (8, flagVal) := by
  unfold Emit.readFlag at hpref ⊢
  cases hd : e.flagsDirty with
  | true =>
    simp only [hd, ↓reduceIte] at hpref ⊢
    exact ⟨env, hrel, envExtends_refl e env, hdirty hd⟩
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at hpref ⊢
    obtain ⟨ev1, hr1, he1, h1⟩ :=
      readArchFlag_sim hrel.run hpref hrel.ccBounds hcond (hrel.flagsClean hd) hcondOk
    rw [boolNat_beq1_c hflt] at h1
    refine ⟨ev1, hrel.extEnv hr1 he1 ?_ ?_ ?_ ?_ ?_ ?_ ?_, he1, h1⟩ <;>
      simp [Emit.readArchFlag, Emit.freshTmp]

private theorem readCodecReg64_sim {l : Layout} {types : List Nat} {sc : Codec.Scratch} {e : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State} {off val : Nat}
    (hrel : CodecEmitRel l types sc e g0 g env s0 s)
    (hpref : (e.freshTmp 64 (.get off 64)).2.types <+: types)
    (hrd : g.read off 64 = .ok val)
    (hlt : val < Vex.bitMod 64) :
    ∃ env',
      CodecEmitRel l types sc (e.freshTmp 64 (.get off 64)).2 g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' (e.freshTmp 64 (.get off 64)).1 = .ok (64, val) := by
  obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hrel.run hpref rfl hlt (evalExpr_get hrd)
  exact ⟨ev1, hrel.extEnv hr1 he1 rfl rfl rfl rfl rfl rfl rfl, he1, h1⟩

private theorem readCodecReg32_sim {l : Layout} {types : List Nat} {sc : Codec.Scratch} {e : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State} {off val : Nat}
    (hrel : CodecEmitRel l types sc e g0 g env s0 s)
    (hpref : ((e.freshTmp 64 (.get off 64)).2.freshTmp 32 (.op "Iop_64to32" [.tmp (e.freshTmp 64 (.get off 64)).1])).2.types <+: types)
    (hrd : g.read off 64 = .ok val)
    (hlt : val < Vex.bitMod 64) :
    ∃ env',
      CodecEmitRel l types sc ((e.freshTmp 64 (.get off 64)).2.freshTmp 32 (.op "Iop_64to32" [.tmp (e.freshTmp 64 (.get off 64)).1])).2 g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' ((e.freshTmp 64 (.get off 64)).2.freshTmp 32 (.op "Iop_64to32" [.tmp (e.freshTmp 64 (.get off 64)).1])).1 = .ok (32, val % Vex.bitMod 32) := by
  have hp1 : (e.freshTmp 64 (.get off 64)).2.types <+: types :=
    prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
  obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hrel.run hp1 rfl hlt (evalExpr_get hrd)
  have hlt32 : val % Vex.bitMod 32 < Vex.bitMod 32 := Nat.mod_lt _ (by decide)
  obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hpref rfl hlt32 (evalExpr_op1 (evalExpr_tmp h1) (evalOp_64to32 val))
  have hle : e.types.length ≤ (e.freshTmp 64 (.get off 64)).2.types.length := by simp [Emit.freshTmp]
  exact ⟨ev2, hrel.extEnv hr2 (envExtends_trans hle he1 he2) rfl rfl rfl rfl rfl rfl rfl,
    envExtends_trans hle he1 he2, h2⟩

private theorem readCodecReg8_sim {l : Layout} {types : List Nat} {sc : Codec.Scratch} {e : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State} {off val : Nat}
    (hrel : CodecEmitRel l types sc e g0 g env s0 s)
    (hpref : (e.freshTmp 8 (.get off 8)).2.types <+: types)
    (hrd : g.read off 8 = .ok (val % 256)) :
    ∃ env',
      CodecEmitRel l types sc (e.freshTmp 8 (.get off 8)).2 g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' (e.freshTmp 8 (.get off 8)).1 = .ok (8, val % 256) := by
  obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hrel.run hpref rfl (Nat.mod_lt _ (by decide)) (evalExpr_get hrd)
  exact ⟨ev1, hrel.extEnv hr1 he1 rfl rfl rfl rfl rfl rfl rfl, he1, h1⟩

theorem readCodecVarnode_sim {l : Layout} {types : List Nat} {sc : Codec.Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {vn : Codec.Varnode} {bits tid : Nat} {isB : Bool}
    (hrel : CodecEmitRel l types sc e g0 g env s0 s)
    (hread : readCodecVarnode e vn = .ok (bits, tid, isB, e'))
    (hpref : e'.types <+: types) :
    ∃ val env',
      sc.read vn = .ok val ∧
      bits = 8 * vn.size ∧
      Vex.validWidth bits = true ∧
      val < Vex.bitMod bits ∧
      (isB = true → val < 2) ∧
      CodecEmitRel l types sc e' g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' tid = .ok (bits, val) := by
  cases vn with
  | RAX =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg64_sim hrel hpref (by rw [← hrel.rax_eq]; rfl) hrel.rax_lt
    exact ⟨sc.regs.rax, ev', rfl, rfl, rfl, hrel.rax_lt, (fun h => by cases h), hrel', hext, hlu⟩
  | EAX =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg32_sim hrel hpref (by rw [← hrel.rax_eq]; rfl) hrel.rax_lt
    exact ⟨sc.regs.rax % Codec.modulus 4, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | AL =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg8_sim (val := sc.regs.rax) hrel hpref (by rw [← hrel.rax_eq]; rfl)
    exact ⟨sc.regs.rax % 256, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | RCX =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg64_sim hrel hpref (by rw [← hrel.rcx_eq]; rfl) hrel.rcx_lt
    exact ⟨sc.regs.rcx, ev', rfl, rfl, rfl, hrel.rcx_lt, (fun h => by cases h), hrel', hext, hlu⟩
  | ECX =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg32_sim hrel hpref (by rw [← hrel.rcx_eq]; rfl) hrel.rcx_lt
    exact ⟨sc.regs.rcx % Codec.modulus 4, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | CL =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg8_sim (val := sc.regs.rcx) hrel hpref (by rw [← hrel.rcx_eq]; rfl)
    exact ⟨sc.regs.rcx % 256, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | RDX =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg64_sim hrel hpref (by rw [← hrel.rdx_eq]; rfl) hrel.rdx_lt
    exact ⟨sc.regs.rdx, ev', rfl, rfl, rfl, hrel.rdx_lt, (fun h => by cases h), hrel', hext, hlu⟩
  | EDX =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg32_sim hrel hpref (by rw [← hrel.rdx_eq]; rfl) hrel.rdx_lt
    exact ⟨sc.regs.rdx % Codec.modulus 4, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | DL =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg8_sim (val := sc.regs.rdx) hrel hpref (by rw [← hrel.rdx_eq]; rfl)
    exact ⟨sc.regs.rdx % 256, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | RDI =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg64_sim hrel hpref (by rw [← hrel.rdi_eq]; rfl) hrel.rdi_lt
    exact ⟨sc.regs.rdi, ev', rfl, rfl, rfl, hrel.rdi_lt, (fun h => by cases h), hrel', hext, hlu⟩
  | RSI =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg64_sim hrel hpref (by rw [← hrel.rsi_eq]; rfl) hrel.rsi_lt
    exact ⟨sc.regs.rsi, ev', rfl, rfl, rfl, hrel.rsi_lt, (fun h => by cases h), hrel', hext, hlu⟩
  | ESI =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg32_sim hrel hpref (by rw [← hrel.rsi_eq]; rfl) hrel.rsi_lt
    exact ⟨sc.regs.rsi % Codec.modulus 4, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | SIL =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg8_sim (val := sc.regs.rsi) hrel hpref (by rw [← hrel.rsi_eq]; rfl)
    exact ⟨sc.regs.rsi % 256, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | R8 =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg64_sim hrel hpref (by rw [← hrel.r8_eq]; rfl) hrel.r8_lt
    exact ⟨sc.regs.r8, ev', rfl, rfl, rfl, hrel.r8_lt, (fun h => by cases h), hrel', hext, hlu⟩
  | R8D =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg32_sim hrel hpref (by rw [← hrel.r8_eq]; rfl) hrel.r8_lt
    exact ⟨sc.regs.r8 % Codec.modulus 4, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | R8B =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg8_sim (val := sc.regs.r8) hrel hpref (by rw [← hrel.r8_eq]; rfl)
    exact ⟨sc.regs.r8 % 256, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | R9 =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg64_sim hrel hpref (by rw [← hrel.r9_eq]; rfl) hrel.r9_lt
    exact ⟨sc.regs.r9, ev', rfl, rfl, rfl, hrel.r9_lt, (fun h => by cases h), hrel', hext, hlu⟩
  | R9D =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg32_sim hrel hpref (by rw [← hrel.r9_eq]; rfl) hrel.r9_lt
    exact ⟨sc.regs.r9 % Codec.modulus 4, ev', rfl, rfl, rfl, Nat.mod_lt _ (by decide), (fun h => by cases h), hrel', hext, hlu⟩
  | RSP =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecReg64_sim hrel hpref (by rw [← hrel.rsp_eq]; rfl) hrel.rsp_lt
    exact ⟨sc.regs.rsp, ev', rfl, rfl, rfl, hrel.rsp_lt, (fun h => by cases h), hrel', hext, hlu⟩
  | RIP => cases hread
  | CF =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecFlag_sim hrel hpref (by decide) hrel.cf_lt rfl (fun hd => (hrel.flagsDirty hd).1)
    exact ⟨sc.regs.cf, ev', rfl, rfl, rfl, Nat.lt_trans hrel.cf_lt (by decide), (fun _ => hrel.cf_lt), hrel', hext, hlu⟩
  | PF =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecFlag_sim hrel hpref (by decide) hrel.pf_lt rfl (fun hd => (hrel.flagsDirty hd).2.1)
    exact ⟨sc.regs.pf, ev', rfl, rfl, rfl, Nat.lt_trans hrel.pf_lt (by decide), (fun _ => hrel.pf_lt), hrel', hext, hlu⟩
  | ZF =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecFlag_sim hrel hpref (by decide) hrel.zf_lt rfl (fun hd => (hrel.flagsDirty hd).2.2.1)
    exact ⟨sc.regs.zf, ev', rfl, rfl, rfl, Nat.lt_trans hrel.zf_lt (by decide), (fun _ => hrel.zf_lt), hrel', hext, hlu⟩
  | SF =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecFlag_sim hrel hpref (by decide) hrel.sf_lt rfl (fun hd => (hrel.flagsDirty hd).2.2.2.1)
    exact ⟨sc.regs.sf, ev', rfl, rfl, rfl, Nat.lt_trans hrel.sf_lt (by decide), (fun _ => hrel.sf_lt), hrel', hext, hlu⟩
  | OF =>
    cases hread
    obtain ⟨ev', hrel', hext, hlu⟩ := readCodecFlag_sim hrel hpref (by decide) hrel.of_lt rfl (fun hd => (hrel.flagsDirty hd).2.2.2.2)
    exact ⟨sc.regs.of_, ev', rfl, rfl, rfl, Nat.lt_trans hrel.of_lt (by decide), (fun _ => hrel.of_lt), hrel', hext, hlu⟩
  | k n v =>
    unfold readCodecVarnode at hread; simp only [Except.bind, bind] at hread
    cases hb : bytesToBits n with
    | error _ => simp [hb] at hread
    | ok b =>
      simp only [hb] at hread
      by_cases hv : v < Vex.bitMod b
      · simp only [hv, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hread
        rcases hread with ⟨rfl, rfl, rfl, rfl⟩
        have hvw : Vex.validWidth b = true := by
          rcases bytesToBits_ok hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        have hnb : b = 8 * n ∧ n ∈ [1, 4, 8] := by
          rcases bytesToBits_ok hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        obtain ⟨ev', hr', hext, hlu⟩ := freshTmp_step hrel.run hpref hvw hv (evalExpr_const hvw hv)
        have hmod : v < Codec.modulus n := by rw [Codec.modulus, ← hnb.1]; exact hv
        have hsc : sc.read (.k n v) = .ok v := by simp [Codec.Scratch.read, hnb.2, hmod]
        have hbool : (b == 8 && decide (v < 2)) = true → v < 2 := by
          intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
        exact ⟨v, ev', hsc, hnb.1, hvw, hv, hbool,
          hrel.extEnv hr' hext rfl rfl rfl rfl rfl rfl rfl, hext, hlu⟩
      · simp [hv, throw, throwThe, MonadExceptOf.throw] at hread
  | u off n =>
    unfold readCodecVarnode at hread; simp only [Except.bind, bind] at hread
    cases hb : bytesToBits n with
    | error _ => simp [hb] at hread
    | ok b =>
      simp only [hb] at hread
      cases hf : e.tempMap.find? (·.1 == off) with
      | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hread
      | some entry =>
        rcases entry with ⟨_, sz, tid0, isB0⟩; simp only [hf] at hread
        by_cases hsz : sz = n
        · subst hsz
          simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hread
          rcases hread with ⟨rfl, rfl, rfl, rfl⟩
          have ht := hrel.tempsRel off
          unfold TempsRelCodec at ht
          cases hsc : sc.temps.find? (·.1 == off) with
          | none => simp [hsc, hf] at ht
          | some scEntry =>
            rcases scEntry with ⟨_, n0, val⟩; simp only [hsc, hf] at ht
            rcases ht with ⟨hnEq, _, hval_lt, hlu, hbool⟩
            have hnb : b = 8 * n0 ∧ Vex.validWidth b = true := by
              rw [hnEq] at hb
              rcases bytesToBits_ok hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Vex.validWidth]
            rw [← hnb.1] at hval_lt hlu
            exact ⟨val, env, by simp [Codec.Scratch.read, hsc, hnEq, pure, Except.pure],
              by rw [hnb.1, hnEq]; rfl, hnb.2, hval_lt, hbool,
              hrel, envExtends_refl e env, hlu⟩
        · have hne : (sz == n) = false := beq_false_of_ne hsz
          simp [hne, throw, throwThe, MonadExceptOf.throw] at hread

private theorem replaceLow32_lt {old x : Nat} (ho : old < Vex.bitMod 64) (hx : x < Vex.bitMod 32) :
    Codec.replaceLow32 old x < Vex.bitMod 64 := by
  unfold Codec.replaceLow32 Codec.modulus Vex.bitMod at *
  have : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  have : 2 ^ (8 * 4) = 2 ^ 32 := by decide
  omega

private theorem tempsRel_ext_codec {l : Layout} {types : List Nat} {sc : Codec.Scratch} {e : Emit}
    {g0 g : Vex.Guest} {env ev' : Vex.TempEnv} {s0 s : State}
    (hrel : CodecEmitRel l types sc e g0 g env s0 s) (hext : EnvExtends e env ev') (off : Nat) :
    TempsRelCodec sc e ev' off := by
  unfold TempsRelCodec
  have ht := hrel.tempsRel off
  unfold TempsRelCodec at ht
  cases h1 : sc.temps.find? (·.1 == off) with
  | none =>
    cases h2 : e.tempMap.find? (·.1 == off) with
    | none => trivial
    | some _ => simp [h1, h2] at ht
  | some _ =>
    cases h2 : e.tempMap.find? (·.1 == off) with
    | none => simp [h1, h2] at ht
    | some _ =>
      simp only [h1, h2] at ht ⊢
      rcases ht with ⟨hn, hnw, hv, hl, hb0⟩
      exact ⟨hn, hnw, hv, hext.preserve hrel.run hl, hb0⟩

theorem writeCodecVarnode_sim {l : Layout} {types : List Nat} {sc : Codec.Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {dst : Codec.Varnode} {bits valTmp val : Nat} {isB : Bool}
    (hrel : CodecEmitRel l types sc e g0 g env s0 s)
    (hwr : writeCodecVarnode e dst bits valTmp isB = .ok e')
    (hpref : e'.types <+: types)
    (hlu : Vex.lookupTemp env valTmp = .ok (bits, val))
    (hval_lt : val < Vex.bitMod bits)
    (hbool : isB = true → val < 2) :
    ∃ sc' g' env',
      sc.write dst val = .ok sc' ∧
      CodecEmitRel l types sc' e' g0 g' env' s0 s := by
  have hMod4 : Codec.modulus 4 = Vex.bitMod 32 := rfl
  unfold writeCodecVarnode at hwr
  cases dst with
  | RAX =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h64 : bits = 64 := by simpa using hb
      subst h64; cases hwr
      have hrun := putStmt_sim hrel.run (offset := Vex.offRAX) (g' := { g with rax := val })
        (by decide) (evalExpr_tmp hlu) rfl
      exact ⟨_, _, env, rfl, ⟨hrun, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, rfl, hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
        hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hval_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.flagsClean, hrel.flagsDirty, hrel.tempsRel⟩⟩
    · cases hwr
  | EAX =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h32 : bits = 32 := by simpa using hb
      subst h32; cases hwr
      have hnew_lt := replaceLow32_lt hrel.rax_lt hval_lt
      obtain ⟨ev', hr', hext⟩ := putLow32_sim hrel.run hpref (g' := { g with rax := sc.regs.rax / Vex.bitMod 32 * Vex.bitMod 32 + val })
        (by decide) (by rw [← hrel.rax_eq]; rfl) hrel.rax_lt hlu hval_lt rfl
      exact ⟨_, _, ev', rfl, ⟨hr', hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, by simp [Codec.replaceLow32, hMod4],
        hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
        hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hnew_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
        (fun hc => hrel.flagsClean (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hc)),
        (fun hd => by
          obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hd)
          simp only [Emit.putLow32, Emit.freshTmp, Emit.putStmt]
          exact ⟨hext.preserve hrel.run c1, hext.preserve hrel.run c2, hext.preserve hrel.run c3,
            hext.preserve hrel.run c4, hext.preserve hrel.run c5⟩),
        fun off => by simpa [TempsRelCodec, Emit.putLow32, Emit.freshTmp, Emit.putStmt] using tempsRel_ext_codec hrel hext off⟩⟩
    · cases hwr
  | RCX =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h64 : bits = 64 := by simpa using hb
      subst h64; cases hwr
      have hrun := putStmt_sim hrel.run (offset := Vex.offRCX) (g' := { g with rcx := val })
        (by decide) (evalExpr_tmp hlu) rfl
      exact ⟨_, _, env, rfl, ⟨hrun, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, rfl, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
        hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hval_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.flagsClean, hrel.flagsDirty, hrel.tempsRel⟩⟩
    · cases hwr
  | ECX =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h32 : bits = 32 := by simpa using hb
      subst h32; cases hwr
      have hnew_lt := replaceLow32_lt hrel.rcx_lt hval_lt
      obtain ⟨ev', hr', hext⟩ := putLow32_sim hrel.run hpref (g' := { g with rcx := sc.regs.rcx / Vex.bitMod 32 * Vex.bitMod 32 + val })
        (by decide) (by rw [← hrel.rcx_eq]; rfl) hrel.rcx_lt hlu hval_lt rfl
      exact ⟨_, _, ev', rfl, ⟨hr', hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, by simp [Codec.replaceLow32, hMod4],
        hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
        hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hnew_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
        (fun hc => hrel.flagsClean (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hc)),
        (fun hd => by
          obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hd)
          simp only [Emit.putLow32, Emit.freshTmp, Emit.putStmt]
          exact ⟨hext.preserve hrel.run c1, hext.preserve hrel.run c2, hext.preserve hrel.run c3,
            hext.preserve hrel.run c4, hext.preserve hrel.run c5⟩),
        fun off => by simpa [TempsRelCodec, Emit.putLow32, Emit.freshTmp, Emit.putStmt] using tempsRel_ext_codec hrel hext off⟩⟩
    · cases hwr
  | RDX =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h64 : bits = 64 := by simpa using hb
      subst h64; cases hwr
      have hrun := putStmt_sim hrel.run (offset := Vex.offRDX) (g' := { g with rdx := val })
        (by decide) (evalExpr_tmp hlu) rfl
      exact ⟨_, _, env, rfl, ⟨hrun, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, rfl, hrel.r8_eq, hrel.r9_eq,
        hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hval_lt, hrel.r8_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.flagsClean, hrel.flagsDirty, hrel.tempsRel⟩⟩
    · cases hwr
  | EDX =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h32 : bits = 32 := by simpa using hb
      subst h32; cases hwr
      have hnew_lt := replaceLow32_lt hrel.rdx_lt hval_lt
      obtain ⟨ev', hr', hext⟩ := putLow32_sim hrel.run hpref (g' := { g with rdx := sc.regs.rdx / Vex.bitMod 32 * Vex.bitMod 32 + val })
        (by decide) (by rw [← hrel.rdx_eq]; rfl) hrel.rdx_lt hlu hval_lt rfl
      exact ⟨_, _, ev', rfl, ⟨hr', hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, by simp [Codec.replaceLow32, hMod4],
        hrel.r8_eq, hrel.r9_eq,
        hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hnew_lt, hrel.r8_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
        (fun hc => hrel.flagsClean (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hc)),
        (fun hd => by
          obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hd)
          simp only [Emit.putLow32, Emit.freshTmp, Emit.putStmt]
          exact ⟨hext.preserve hrel.run c1, hext.preserve hrel.run c2, hext.preserve hrel.run c3,
            hext.preserve hrel.run c4, hext.preserve hrel.run c5⟩),
        fun off => by simpa [TempsRelCodec, Emit.putLow32, Emit.freshTmp, Emit.putStmt] using tempsRel_ext_codec hrel hext off⟩⟩
    · cases hwr
  | RDI =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h64 : bits = 64 := by simpa using hb
      subst h64; cases hwr
      have hrun := putStmt_sim hrel.run (offset := Vex.offRDI) (g' := { g with rdi := val })
        (by decide) (evalExpr_tmp hlu) rfl
      exact ⟨_, _, env, rfl, ⟨hrun, rfl, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
        hval_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.flagsClean, hrel.flagsDirty, hrel.tempsRel⟩⟩
    · cases hwr
  | RSI =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h64 : bits = 64 := by simpa using hb
      subst h64; cases hwr
      have hrun := putStmt_sim hrel.run (offset := Vex.offRSI) (g' := { g with rsi := val })
        (by decide) (evalExpr_tmp hlu) rfl
      exact ⟨_, _, env, rfl, ⟨hrun, hrel.rdi_eq, rfl, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
        hrel.rdi_lt, hval_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.flagsClean, hrel.flagsDirty, hrel.tempsRel⟩⟩
    · cases hwr
  | ESI =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h32 : bits = 32 := by simpa using hb
      subst h32; cases hwr
      have hnew_lt := replaceLow32_lt hrel.rsi_lt hval_lt
      obtain ⟨ev', hr', hext⟩ := putLow32_sim hrel.run hpref (g' := { g with rsi := sc.regs.rsi / Vex.bitMod 32 * Vex.bitMod 32 + val })
        (by decide) (by rw [← hrel.rsi_eq]; rfl) hrel.rsi_lt hlu hval_lt rfl
      exact ⟨_, _, ev', rfl, ⟨hr', hrel.rdi_eq, by simp [Codec.replaceLow32, hMod4], hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq,
        hrel.r8_eq, hrel.r9_eq,
        hrel.rdi_lt, hnew_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
        (fun hc => hrel.flagsClean (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hc)),
        (fun hd => by
          obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hd)
          simp only [Emit.putLow32, Emit.freshTmp, Emit.putStmt]
          exact ⟨hext.preserve hrel.run c1, hext.preserve hrel.run c2, hext.preserve hrel.run c3,
            hext.preserve hrel.run c4, hext.preserve hrel.run c5⟩),
        fun off => by simpa [TempsRelCodec, Emit.putLow32, Emit.freshTmp, Emit.putStmt] using tempsRel_ext_codec hrel hext off⟩⟩
    · cases hwr
  | R8 =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h64 : bits = 64 := by simpa using hb
      subst h64; cases hwr
      have hrun := putStmt_sim hrel.run (offset := Vex.offR8) (g' := { g with r8 := val })
        (by decide) (evalExpr_tmp hlu) rfl
      exact ⟨_, _, env, rfl, ⟨hrun, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq, rfl, hrel.r9_eq,
        hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hval_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.flagsClean, hrel.flagsDirty, hrel.tempsRel⟩⟩
    · cases hwr
  | R8D =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h32 : bits = 32 := by simpa using hb
      subst h32; cases hwr
      have hnew_lt := replaceLow32_lt hrel.r8_lt hval_lt
      obtain ⟨ev', hr', hext⟩ := putLow32_sim hrel.run hpref (g' := { g with r8 := sc.regs.r8 / Vex.bitMod 32 * Vex.bitMod 32 + val })
        (by decide) (by rw [← hrel.r8_eq]; rfl) hrel.r8_lt hlu hval_lt rfl
      exact ⟨_, _, ev', rfl, ⟨hr', hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq,
        by simp [Codec.replaceLow32, hMod4], hrel.r9_eq,
        hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hnew_lt, hrel.r9_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
        (fun hc => hrel.flagsClean (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hc)),
        (fun hd => by
          obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hd)
          simp only [Emit.putLow32, Emit.freshTmp, Emit.putStmt]
          exact ⟨hext.preserve hrel.run c1, hext.preserve hrel.run c2, hext.preserve hrel.run c3,
            hext.preserve hrel.run c4, hext.preserve hrel.run c5⟩),
        fun off => by simpa [TempsRelCodec, Emit.putLow32, Emit.freshTmp, Emit.putStmt] using tempsRel_ext_codec hrel hext off⟩⟩
    · cases hwr
  | R9 =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h64 : bits = 64 := by simpa using hb
      subst h64; cases hwr
      have hrun := putStmt_sim hrel.run (offset := Vex.offR9) (g' := { g with r9 := val })
        (by decide) (evalExpr_tmp hlu) rfl
      exact ⟨_, _, env, rfl, ⟨hrun, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, rfl,
        hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hval_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.flagsClean, hrel.flagsDirty, hrel.tempsRel⟩⟩
    · cases hwr
  | R9D =>
    dsimp only at hwr; split at hwr
    · rename_i hb; have h32 : bits = 32 := by simpa using hb
      subst h32; cases hwr
      have hnew_lt := replaceLow32_lt hrel.r9_lt hval_lt
      obtain ⟨ev', hr', hext⟩ := putLow32_sim hrel.run hpref (g' := { g with r9 := sc.regs.r9 / Vex.bitMod 32 * Vex.bitMod 32 + val })
        (by decide) (by rw [← hrel.r9_eq]; rfl) hrel.r9_lt hlu hval_lt rfl
      exact ⟨_, _, ev', rfl, ⟨hr', hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq,
        hrel.r8_eq, by simp [Codec.replaceLow32, hMod4],
        hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hnew_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
        (fun hc => hrel.flagsClean (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hc)),
        (fun hd => by
          obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty (by simpa [Emit.putLow32, Emit.freshTmp, Emit.putStmt] using hd)
          simp only [Emit.putLow32, Emit.freshTmp, Emit.putStmt]
          exact ⟨hext.preserve hrel.run c1, hext.preserve hrel.run c2, hext.preserve hrel.run c3,
            hext.preserve hrel.run c4, hext.preserve hrel.run c5⟩),
        fun off => by simpa [TempsRelCodec, Emit.putLow32, Emit.freshTmp, Emit.putStmt] using tempsRel_ext_codec hrel hext off⟩⟩
    · cases hwr
  | CF | PF | ZF | SF | OF =>
    all_goals
      dsimp only at hwr
      by_cases hb8 : bits = 8
      · subst hb8; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hwr
        by_cases hisb : isB = true
        · subst hisb; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hwr
          subst hwr
          have hv2 := hbool rfl
          let fl : Vex.Flags := ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩
          have hdirty_bn : e.flagsDirty = true →
              Vex.lookupTemp env e.curCF = .ok (8, boolNat fl.cf) ∧
              Vex.lookupTemp env e.curPF = .ok (8, boolNat fl.pf) ∧
              Vex.lookupTemp env e.curZF = .ok (8, boolNat fl.zf) ∧
              Vex.lookupTemp env e.curSF = .ok (8, boolNat fl.sf) ∧
              Vex.lookupTemp env e.curOF = .ok (8, boolNat fl.of_) := by
            intro hd
            obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty hd
            simpa [fl, boolNat_beq1_c hrel.cf_lt, boolNat_beq1_c hrel.pf_lt, boolNat_beq1_c hrel.zf_lt,
              boolNat_beq1_c hrel.sf_lt, boolNat_beq1_c hrel.of_lt] using ⟨c1, c2, c3, c4, c5⟩
          obtain ⟨ev', hr', hext, hfd', hcf, hpf, hzf, hsf, hof⟩ :=
            ensureFlagsLoaded_sim hrel.run hpref hrel.ccBounds hrel.flagsClean hdirty_bn
          simp only [boolNat_beq1_c hrel.cf_lt, boolNat_beq1_c hrel.pf_lt, boolNat_beq1_c hrel.zf_lt,
            boolNat_beq1_c hrel.sf_lt, boolNat_beq1_c hrel.of_lt] at hcf hpf hzf hsf hof
          have hlu' := hext.preserve hrel.run hlu
          refine ⟨_, g, ev', rfl, ⟨hr'.congr rfl rfl, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
            hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
            ?_, ?_, ?_, ?_, ?_, hrel.ccBounds, (fun hc => by rw [hfd'] at hc; cases hc),
            (fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩),
            fun off => by simpa [TempsRelCodec, ensureFlagsLoaded_tempMap] using tempsRel_ext_codec hrel hext off⟩⟩
          all_goals first | exact hv2 | exact hrel.cf_lt | exact hrel.of_lt | exact hrel.sf_lt | exact hrel.pf_lt | exact hrel.zf_lt | exact hlu' | exact hcf | exact hpf | exact hzf | exact hsf | exact hof
        · have hbf : isB = false := Bool.eq_false_iff.mpr hisb; subst hbf; simp at hwr
      · have hne : (bits != 8) = true := bne_iff_ne.mpr hb8; simp [hne] at hwr
  | u off n =>
    dsimp only at hwr; simp only [Except.bind, bind] at hwr
    by_cases hal : (off % 8 == 0 && (n == 1 || n == 4 || n == 8)) = true
    · simp only [hal, ↓reduceIte] at hwr
      cases hb : bytesToBits n with
      | error _ => simp [hb] at hwr
      | ok eb =>
        simp only [hb] at hwr
        by_cases heq : bits = eb
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hwr
          subst hwr
          have hnb : bits = 8 * n ∧ (n = 1 ∨ n = 4 ∨ n = 8) ∧ n ∈ [1, 4, 8] := by
            rcases bytesToBits_ok hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have hmod0 : off % 8 = 0 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hal; exact hal.1
          have hwrOk : sc.write (.u off n) val = .ok { sc with temps := (off, n, val) :: sc.temps } := by
            unfold Codec.Scratch.write
            rcases hnb.2.1 with rfl | rfl | rfl <;> simp [hmod0]
          refine ⟨{ sc with temps := (off, n, val) :: sc.temps }, g, env, hwrOk,
            ⟨hrel.run.congr rfl rfl, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
             hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
             hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
             hrel.ccBounds, hrel.flagsClean, hrel.flagsDirty, ?_⟩⟩
          intro off'
          unfold TempsRelCodec
          by_cases hsame : off = off'
          · subst hsame
            dsimp only [List.find?]
            rw [beq_self_eq_true]
            exact ⟨rfl, hnb.2.1, hnb.1 ▸ hval_lt, hnb.1 ▸ hlu, hbool⟩
          · have hne : (off == off') = false := beq_false_of_ne hsame
            dsimp only [List.find?]
            rw [hne]
            exact hrel.tempsRel off'
        · have hne : (bits == eb) = false := beq_false_of_ne heq
          simp [hne, throw, throwThe, MonadExceptOf.throw] at hwr
    · simp [hal, throw, throwThe, MonadExceptOf.throw] at hwr
  | k _ _ | AL | CL | DL | SIL | R8B | RSP | RIP => cases hwr

/-! ## Emitter metadata preservation helpers -/

private theorem swarPopcount_meta_c {e e' : Emit} {inBits tmpId out : Nat}
    (h : e.swarPopcount inBits tmpId = .ok (out, e')) :
    e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.swarPopcount at h
  split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem emitShift_meta_c {e e' : Emit} {p : String} {aB aT bB bT out : Nat}
    (h : e.emitShift p aB aT bB bT = .ok (out, e')) :
    e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.emitShift at h; simp only [Except.bind, bind] at h
  cases hop : opForWidth p aB with
  | error _ => simp [hop] at h
  | ok _ => simp only [hop] at h; split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem emitCmp_meta_c {e e' : Emit} {k : String} {b aT bT out : Nat}
    (h : e.emitCmp k b aT bT = .ok (out, e')) :
    e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.emitCmp at h
  split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem emitCarry_meta_c {e e' : Emit} {b aT bT out : Nat}
    (h : e.emitCarry b aT bT = .ok (out, e')) :
    e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.emitCarry at h; simp only [Except.bind, bind] at h
  cases hop : opForWidth "Iop_Add" b with
  | error _ => simp [hop] at h
  | ok _ =>
    simp only [hop] at h
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitCmp_meta_c h
    exact ⟨m1, m2, m3, m4, m5, m6, m7⟩

private theorem emitSCarry_meta_c {e e' : Emit} {b aT bT out : Nat}
    (h : e.emitSCarry b aT bT = .ok (out, e')) :
    e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.emitSCarry at h; simp only [Except.bind, bind] at h
  cases h1 : opForWidth "Iop_Add" b with
  | error _ => simp [h1] at h
  | ok _ =>
    simp only [h1] at h
    cases h2 : opForWidth "Iop_Xor" b with
    | error _ => simp [h2] at h
    | ok _ =>
      simp only [h2] at h
      cases h3 : opForWidth "Iop_And" b with
      | error _ => simp [h3] at h
      | ok _ =>
        simp only [h3] at h
        cases h4 : opForWidth "Iop_Shr" b with
        | error _ => simp [h4] at h
        | ok _ =>
          simp only [h4] at h; split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem emitSBorrow_meta_c {e e' : Emit} {b aT bT out : Nat}
    (h : e.emitSBorrow b aT bT = .ok (out, e')) :
    e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.emitSBorrow at h; simp only [Except.bind, bind] at h
  cases h1 : opForWidth "Iop_Sub" b with
  | error _ => simp [h1] at h
  | ok _ =>
    simp only [h1] at h
    cases h2 : opForWidth "Iop_Xor" b with
    | error _ => simp [h2] at h
    | ok _ =>
      simp only [h2] at h
      cases h3 : opForWidth "Iop_And" b with
      | error _ => simp [h3] at h
      | ok _ =>
        simp only [h3] at h
        cases h4 : opForWidth "Iop_Shr" b with
        | error _ => simp [h4] at h
        | ok _ =>
          simp only [h4] at h; split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Unary and binary op simulation -/

theorem emitCodecUnary_sim {l : Layout} {types : List Nat} {sc : Codec.Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {op : Codec.Unary} {dst a : Codec.Varnode}
    (hrel : CodecEmitRel l types sc e g0 g env s0 s)
    (hu : emitCodecUnary e op dst a = .ok e')
    (hpref : e'.types <+: types) :
    ∃ sc' g' env',
      op.widths dst.size a.size = true ∧
      (do let v ← sc.read a; sc.write dst (op.eval dst.size a.size v)) = .ok sc' ∧
      CodecEmitRel l types sc' e' g0 g' env' s0 s := by
  unfold emitCodecUnary at hu; simp only [Except.bind, bind] at hu
  by_cases hw : op.widths dst.size a.size = true
  · simp only [hw, ↓reduceIte] at hu
    cases hdb : bytesToBits dst.size with
    | error _ => simp [hdb] at hu
    | ok dstBits =>
      simp only [hdb] at hu
      cases hra : readCodecVarnode e a with
      | error _ => simp [hra] at hu
      | ok ra =>
        rcases ra with ⟨aBits, aTmp, aBool, e1⟩; simp only [hra] at hu
        have hdb_eq : dstBits = 8 * dst.size := by
          rcases bytesToBits_ok hdb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        cases op with
        | COPY =>
          simp only [pure, Except.pure] at hu
          have hp1 : e1.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hu) hpref
          obtain ⟨va, ev1, hra_ok, haB, _, hva_lt, haBool, hrel1, _, hluA⟩ :=
            readCodecVarnode_sim hrel hra hp1
          simp only [Codec.Unary.widths, beq_iff_eq] at hw
          have hda : dstBits = aBits := by omega
          subst hda
          obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
            writeCodecVarnode_sim hrel1 hu hpref hluA hva_lt haBool
          exact ⟨sc', g', ev', by simp [Codec.Unary.widths, hw],
            by simp [hra_ok, Codec.Unary.eval, hwr_ok, Except.bind, bind], hrel'⟩
        | INT_ZEXT =>
          dsimp only at hu
          have hstep : ∀ (opName : String)
              (hu' : writeCodecVarnode (e1.freshTmp dstBits (.op opName [.tmp aTmp])).2 dst dstBits
                       (e1.freshTmp dstBits (.op opName [.tmp aTmp])).1 false = .ok e')
              (hdV : Vex.validWidth dstBits = true)
              (hle : aBits ≤ dstBits)
              (hev : ∀ va, va < Vex.bitMod aBits → Vex.evalOp opName [(aBits, va)] = .ok (dstBits, va)),
              ∃ sc' g' env',
                Codec.Unary.INT_ZEXT.widths dst.size a.size = true ∧
                (do let v ← sc.read a; sc.write dst (Codec.Unary.INT_ZEXT.eval dst.size a.size v)) = .ok sc' ∧
                CodecEmitRel l types sc' e' g0 g' env' s0 s := by
            intro opName hu' hdV hle hev
            have hp2 : (e1.freshTmp dstBits (.op opName [.tmp aTmp])).2.types <+: types :=
              List.IsPrefix.trans (writeCodecVarnode_prefix hu') hpref
            have hp1 : e1.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp2
            obtain ⟨va, ev1, hra_ok, _, _, hva_lt, _, hrel1, _, hluA⟩ := readCodecVarnode_sim hrel hra hp1
            have hltD : va < Vex.bitMod dstBits :=
              Nat.lt_of_lt_of_le hva_lt (Nat.pow_le_pow_right (by decide) hle)
            obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hrel1.run hp2 hdV hltD
              (evalExpr_op1 (evalExpr_tmp hluA) (hev va hva_lt))
            have hrel2 := hrel1.extEnv hr2 he2 rfl rfl rfl rfl rfl rfl rfl
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeCodecVarnode_sim hrel2 hu' hpref h2 hltD (fun h => by cases h)
            exact ⟨sc', g', ev', hw, by simp [hra_ok, Codec.Unary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          split at hu
          · simp only [pure, Except.pure] at hu
            exact hstep "Iop_8Uto32" hu rfl (by decide) (fun va hva => by
              have hva' : va < 256 := hva
              rw [evalOp_8Uto32, Nat.mod_eq_of_lt hva'])
          · simp only [pure, Except.pure] at hu
            exact hstep "Iop_8Uto64" hu rfl (by decide) (fun va hva => by
              have hva' : va < 256 := hva
              rw [evalOp_8Uto64, Nat.mod_eq_of_lt hva'])
          · simp only [pure, Except.pure] at hu
            exact hstep "Iop_32Uto64" hu rfl (by decide) (fun va hva => by rw [evalOp_32Uto64, Nat.mod_eq_of_lt hva])
          · cases hu
        | INT_SEXT =>
          dsimp only at hu
          have hstep : ∀ (opName : String)
              (hu' : writeCodecVarnode (e1.freshTmp dstBits (.op opName [.tmp aTmp])).2 dst dstBits
                       (e1.freshTmp dstBits (.op opName [.tmp aTmp])).1 false = .ok e')
              (hdV : Vex.validWidth dstBits = true)
              (hres : ∀ va, va < Vex.bitMod aBits →
                Vex.evalOp opName [(aBits, va)] = .ok (dstBits, Codec.Unary.INT_SEXT.eval dst.size a.size va) ∧
                Codec.Unary.INT_SEXT.eval dst.size a.size va < Vex.bitMod dstBits),
              ∃ sc' g' env',
                Codec.Unary.INT_SEXT.widths dst.size a.size = true ∧
                (do let v ← sc.read a; sc.write dst (Codec.Unary.INT_SEXT.eval dst.size a.size v)) = .ok sc' ∧
                CodecEmitRel l types sc' e' g0 g' env' s0 s := by
            intro opName hu' hdV hres
            have hp2 : (e1.freshTmp dstBits (.op opName [.tmp aTmp])).2.types <+: types :=
              List.IsPrefix.trans (writeCodecVarnode_prefix hu') hpref
            have hp1 : e1.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp2
            obtain ⟨va, ev1, hra_ok, _, _, hva_lt, _, hrel1, _, hluA⟩ := readCodecVarnode_sim hrel hra hp1
            obtain ⟨hop, hltD⟩ := hres va hva_lt
            obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hrel1.run hp2 hdV hltD
              (evalExpr_op1 (evalExpr_tmp hluA) hop)
            have hrel2 := hrel1.extEnv hr2 he2 rfl rfl rfl rfl rfl rfl rfl
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeCodecVarnode_sim hrel2 hu' hpref h2 hltD (fun h => by cases h)
            exact ⟨sc', g', ev', hw, by simp [hra_ok, hwr_ok, Except.bind, bind], hrel'⟩
          split at hu
          · simp only [pure, Except.pure] at hu
            rename_i ha8 hd32
            have hp2 : (e1.freshTmp 32 (.op "Iop_8Sto32" [.tmp aTmp])).2.types <+: types :=
              List.IsPrefix.trans (writeCodecVarnode_prefix hu) hpref
            have hp1 : e1.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp2
            obtain ⟨va, ev1, hra_ok, haB, _, hva_lt, _, hrel1, _, hluA⟩ := readCodecVarnode_sim hrel hra hp1
            have hasz : a.size = 1 := by omega
            have hdsz : dst.size = 4 := by omega
            have hsext : (if va < 128 then va else Vex.bitMod 32 - 256 + va) =
                Codec.Unary.INT_SEXT.eval dst.size a.size va := by
              rw [hasz, hdsz]; rfl
            have hltD : (if va < 128 then va else Vex.bitMod 32 - 256 + va) < Vex.bitMod 32 := by
              unfold Vex.bitMod at hva_lt ⊢; split <;> omega
            obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hrel1.run hp2 rfl hltD
              (evalExpr_op1 (evalExpr_tmp hluA) (evalOp_8Sto32 va))
            have hrel2 := hrel1.extEnv hr2 he2 rfl rfl rfl rfl rfl rfl rfl
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeCodecVarnode_sim hrel2 hu hpref h2 hltD (fun h => by cases h)
            rw [hsext] at hwr_ok
            exact ⟨sc', g', ev', hw, by simp [hra_ok, hwr_ok, Except.bind, bind], hrel'⟩
          · simp only [pure, Except.pure] at hu
            rename_i ha8 hd64
            have hp2 : (e1.freshTmp 64 (.op "Iop_8Sto64" [.tmp aTmp])).2.types <+: types :=
              List.IsPrefix.trans (writeCodecVarnode_prefix hu) hpref
            have hp1 : e1.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp2
            obtain ⟨va, ev1, hra_ok, haB, _, hva_lt, _, hrel1, _, hluA⟩ := readCodecVarnode_sim hrel hra hp1
            have hasz : a.size = 1 := by omega
            have hdsz : dst.size = 8 := by omega
            have hsext : (if va < 128 then va else Vex.bitMod 64 - 256 + va) =
                Codec.Unary.INT_SEXT.eval dst.size a.size va := by
              rw [hasz, hdsz]; rfl
            have hltD : (if va < 128 then va else Vex.bitMod 64 - 256 + va) < Vex.bitMod 64 := by
              unfold Vex.bitMod at hva_lt ⊢; split <;> omega
            obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hrel1.run hp2 rfl hltD
              (evalExpr_op1 (evalExpr_tmp hluA) (evalOp_8Sto64 va))
            have hrel2 := hrel1.extEnv hr2 he2 rfl rfl rfl rfl rfl rfl rfl
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeCodecVarnode_sim hrel2 hu hpref h2 hltD (fun h => by cases h)
            rw [hsext] at hwr_ok
            exact ⟨sc', g', ev', hw, by simp [hra_ok, hwr_ok, Except.bind, bind], hrel'⟩
          · simp only [pure, Except.pure] at hu
            rename_i ha32 hd64
            have hp2 : (e1.freshTmp 64 (.op "Iop_32Sto64" [.tmp aTmp])).2.types <+: types :=
              List.IsPrefix.trans (writeCodecVarnode_prefix hu) hpref
            have hp1 : e1.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp2
            obtain ⟨va, ev1, hra_ok, haB, _, hva_lt, _, hrel1, _, hluA⟩ := readCodecVarnode_sim hrel hra hp1
            have hasz : a.size = 4 := by omega
            have hdsz : dst.size = 8 := by omega
            have hsext : (if va < Vex.bitMod 31 then va else Vex.bitMod 64 - Vex.bitMod 32 + va) =
                Codec.Unary.INT_SEXT.eval dst.size a.size va := by
              rw [hasz, hdsz]; rfl
            have hltD : (if va < Vex.bitMod 31 then va else Vex.bitMod 64 - Vex.bitMod 32 + va) < Vex.bitMod 64 := by
              unfold Vex.bitMod at hva_lt ⊢; split <;> omega
            obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hrel1.run hp2 rfl hltD
              (evalExpr_op1 (evalExpr_tmp hluA) (evalOp_32Sto64 va))
            have hrel2 := hrel1.extEnv hr2 he2 rfl rfl rfl rfl rfl rfl rfl
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeCodecVarnode_sim hrel2 hu hpref h2 hltD (fun h => by cases h)
            rw [hsext] at hwr_ok
            exact ⟨sc', g', ev', hw, by simp [hra_ok, hwr_ok, Except.bind, bind], hrel'⟩
          · cases hu
        | BOOL_NEGATE =>
          simp only [pure, Except.pure] at hu
          let s1 := e1.freshTmp 1 (.op "Iop_CmpEQ8" [.tmp aTmp, .const 8 0])
          let s2 := s1.2.freshTmp 8 (.op "Iop_1Uto8" [.tmp s1.1])
          have hp2 : s2.2.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hu) hpref
          have hp1 : s1.2.types <+: types := List.IsPrefix.trans (by simp [s2, Emit.freshTmp]) hp2
          have hp0 : e1.types <+: types := List.IsPrefix.trans (by simp [s1, Emit.freshTmp]) hp1
          obtain ⟨va, ev1, hra_ok, haB, _, _, _, hrel1, _, hluA⟩ := readCodecVarnode_sim hrel hra hp0
          simp only [Codec.Unary.widths, Bool.and_eq_true, beq_iff_eq] at hw
          have ha8 : aBits = 8 := by omega
          have hd8 : dstBits = 8 := by omega
          subst ha8; subst hd8
          have hneg2 : (if va == 0 then 1 else 0) < 2 := by by_cases h : va = 0 <;> simp [h]
          obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hrel1.run hp1 rfl hneg2
            (evalExpr_op2 (evalExpr_tmp hluA) (evalExpr_const rfl (by decide)) (evalOp_cmpEQ8 va 0))
          have hmod_lt : (if (va == 0) = true then 1 else 0) % 2 < 256 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
          obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp2 rfl hmod_lt
            (evalExpr_op1 (evalExpr_tmp h2) (evalOp_1Uto8 _))
          rw [Nat.mod_eq_of_lt hneg2] at h3
          have hle1 : e1.types.length ≤ s1.2.types.length := by simp [s1, Emit.freshTmp]
          have hrel3 := hrel1.extEnv hr3 (envExtends_trans hle1 he2 he3) rfl rfl rfl rfl rfl rfl rfl
          obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
            writeCodecVarnode_sim hrel3 hu hpref h3 (Nat.lt_trans hneg2 (by decide)) (fun _ => hneg2)
          have hbe : (if (va == 0) = true then 1 else 0) = if va = 0 then 1 else 0 := by
            by_cases h : va = 0 <;> simp [h]
          rw [hbe] at hwr_ok
          exact ⟨sc', g', ev', by simp [Codec.Unary.widths, hw.1, hw.2],
            by simp [hra_ok, Codec.Unary.eval, hwr_ok, Except.bind, bind], hrel'⟩
        | POPCOUNT =>
          dsimp only at hu
          cases hpc : e1.swarPopcount aBits aTmp with
          | error _ => simp [hpc] at hu
          | ok p =>
            rcases p with ⟨resTmp, e2⟩; simp only [hpc, pure, Except.pure] at hu
            have hp2 : e2.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hu) hpref
            have hp1 : e1.types <+: types := List.IsPrefix.trans (swarPopcount_prefix hpc) hp2
            obtain ⟨va, ev1, hra_ok, haB, _, hva_lt, _, hrel1, _, hluA⟩ := readCodecVarnode_sim hrel hra hp1
            simp only [Codec.Unary.widths, beq_iff_eq] at hw
            have hd8 : dstBits = 8 := by omega
            subst hd8
            obtain ⟨ev2, hr2, he2, h2⟩ := swarPopcount_sim hrel1.run hpc hp2 hluA hva_lt
            obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := swarPopcount_meta_c hpc
            have hrel2 := hrel1.extEnv hr2 he2 m1 m2 m3 m4 m5 m6 m7
            have hcpop_lt : (BitVec.ofNat aBits va).cpop.toNat < 256 := by
              have hle : (BitVec.ofNat aBits va).cpop.toNat ≤ aBits := by
                have := BitVec.toNat_cpop_le (BitVec.ofNat aBits va); omega
              have haw : aBits = 8 ∨ aBits = 32 ∨ aBits = 64 := by
                unfold Emit.swarPopcount at hpc
                split at hpc
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · cases hpc
              omega
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeCodecVarnode_sim hrel2 hu hpref h2 hcpop_lt (fun h => by cases h)
            rw [haB] at hwr_ok
            exact ⟨sc', g', ev', by simp [Codec.Unary.widths, hw],
              by simp [hra_ok, Codec.Unary.eval, hwr_ok, Except.bind, bind], hrel'⟩
  · simp [hw, throw, throwThe, MonadExceptOf.throw] at hu

theorem emitCodecBinary_sim {l : Layout} {types : List Nat} {sc : Codec.Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {op : Codec.Binary} {dst a b : Codec.Varnode}
    (hrel : CodecEmitRel l types sc e g0 g env s0 s)
    (hb : emitCodecBinary e op dst a b = .ok e')
    (hpref : e'.types <+: types) :
    ∃ sc' g' env',
      op.widths dst.size a.size b.size = true ∧
      (do let va ← sc.read a; let vb ← sc.read b; sc.write dst (op.eval a.size va vb)) = .ok sc' ∧
      CodecEmitRel l types sc' e' g0 g' env' s0 s := by
  unfold emitCodecBinary at hb; simp only [Except.bind, bind] at hb
  by_cases hw : op.widths dst.size a.size b.size = true
  · simp only [hw, ↓reduceIte] at hb
    cases hdb : bytesToBits dst.size with
    | error _ => simp [hdb] at hb
    | ok dstBits =>
      simp only [hdb] at hb
      cases hra : readCodecVarnode e a with
      | error _ => simp [hra] at hb
      | ok ra =>
        rcases ra with ⟨aBits, aTmp, aBool, e1⟩; simp only [hra] at hb
        cases hrb : readCodecVarnode e1 b with
        | error _ => simp [hrb] at hb
        | ok rb =>
          rcases rb with ⟨bBits, bTmp, bBool, e2⟩; simp only [hrb] at hb
          have hdb_eq : dstBits = 8 * dst.size := by
            rcases bytesToBits_ok hdb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have hreadBoth : ∀ (hp2 : e2.types <+: types),
              ∃ va vb ev2,
                sc.read a = .ok va ∧ sc.read b = .ok vb ∧
                aBits = 8 * a.size ∧ bBits = 8 * b.size ∧
                Vex.validWidth aBits = true ∧
                va < Vex.bitMod aBits ∧ vb < Vex.bitMod bBits ∧
                (aBool = true → va < 2) ∧ (bBool = true → vb < 2) ∧
                CodecEmitRel l types sc e2 g0 g ev2 s0 s ∧
                Vex.lookupTemp ev2 aTmp = .ok (aBits, va) ∧
                Vex.lookupTemp ev2 bTmp = .ok (bBits, vb) := by
            intro hp2
            have hp1 : e1.types <+: types := List.IsPrefix.trans (readCodecVarnode_prefix hrb) hp2
            obtain ⟨va, ev1, hra_ok, haB, haV, hva_lt, haBool, hrel1, _, hluA⟩ :=
              readCodecVarnode_sim hrel hra hp1
            obtain ⟨vb, ev2, hrb_ok, hbB, _, hvb_lt, hbBool, hrel2, hext2, hluB⟩ :=
              readCodecVarnode_sim hrel1 hrb hp2
            exact ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, haV, hva_lt, hvb_lt, haBool, hbBool,
              hrel2, hext2.preserve hrel1.run hluA, hluB⟩
          -- Helper for same-width arithmetic/bitwise ops
          have hbinSame : ∀ (prefixStr : String) (f : Nat → Nat → Nat) (isBoolRes : Bool),
              (do let n ← opForWidth prefixStr aBits
                  let p := e2.freshTmp aBits (.op n [.tmp aTmp, .tmp bTmp])
                  writeCodecVarnode p.2 dst dstBits p.1 isBoolRes) = .ok e' →
              dst.size = a.size ∧ a.size = b.size →
              (∀ nm va vb, opForWidth prefixStr aBits = .ok nm →
                aBits = 8 * a.size →
                va < Vex.bitMod aBits → vb < Vex.bitMod aBits →
                Vex.evalOp nm [(aBits, va), (aBits, vb)] = .ok (aBits, f va vb) ∧
                f va vb < Vex.bitMod aBits ∧
                (isBoolRes = true → (aBool = true → va < 2) → (bBool = true → vb < 2) → f va vb < 2) ∧
                f va vb = op.eval a.size va vb) →
              ∃ sc' g' env',
                op.widths dst.size a.size b.size = true ∧
                (do let va ← sc.read a; let vb ← sc.read b; sc.write dst (op.eval a.size va vb)) = .ok sc' ∧
                CodecEmitRel l types sc' e' g0 g' env' s0 s := by
            intro prefixStr f isBoolRes hdo hsz hev
            simp only [Except.bind, bind] at hdo
            cases hop : opForWidth prefixStr aBits with
            | error _ => simp [hop] at hdo
            | ok nm =>
              simp only [hop] at hdo
              have hp3 : (e2.freshTmp aBits (.op nm [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
                List.IsPrefix.trans (writeCodecVarnode_prefix hdo) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, haV, hva_lt, hvb_lt, haBool, hbBool, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              have hab : bBits = aBits := by omega
              have hda : dstBits = aBits := by omega
              rw [hab] at hluB hvb_lt; rw [hda] at hdo
              obtain ⟨hop_ev, hf_lt, hf_bool, hf_eq⟩ := hev nm va vb hop haB hva_lt hvb_lt
              obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hrel2.run hp3 haV hf_lt
                (evalExpr_op2 (evalExpr_tmp hluA) (evalExpr_tmp hluB) hop_ev)
              have hrel3 := hrel2.extEnv hr3 he3 rfl rfl rfl rfl rfl rfl rfl
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeCodecVarnode_sim hrel3 hdo hpref h3 hf_lt (fun h => hf_bool h haBool hbBool)
              rw [hf_eq] at hwr_ok
              exact ⟨sc', g', ev', hw, by simp [hra_ok, hrb_ok, hwr_ok, Except.bind, bind], hrel'⟩
          -- Helper for comparison ops (`EQ`, `NE`, `LTU`, `LTS`)
          have hbinCmp : ∀ (kind : String)
              (hdo : (do let p ← e2.emitCmp kind aBits aTmp bTmp
                         writeCodecVarnode p.2 dst dstBits p.1 true) = .ok e'),
              dst.size = 1 ∧ a.size = b.size →
              (kind = "EQ" ∨ kind = "NE" ∨ kind = "LTU" ∨ kind = "LTS") →
              (∀ va vb, aBits = 8 * a.size →
                (if kind = "EQ" then (if va = vb then 1 else 0)
                 else if kind = "NE" then (if va = vb then 0 else 1)
                 else if kind = "LTU" then (if va < vb then 1 else 0)
                 else (if (BitVec.ofNat aBits va).toInt < (BitVec.ofNat aBits vb).toInt then 1 else 0)) =
                op.eval a.size va vb) →
              ∃ sc' g' env',
                op.widths dst.size a.size b.size = true ∧
                (do let va ← sc.read a; let vb ← sc.read b; sc.write dst (op.eval a.size va vb)) = .ok sc' ∧
                CodecEmitRel l types sc' e' g0 g' env' s0 s := by
            intro kind hdo hsz hkind hspec
            simp only [Except.bind, bind] at hdo
            cases hcm : e2.emitCmp kind aBits aTmp bTmp with
            | error _ => simp [hcm] at hdo
            | ok p =>
              rcases p with ⟨resTmp, e3⟩; simp only [hcm] at hdo
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hdo) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitCmp_prefix hcm) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              have hab : bBits = aBits := by omega
              have hd8 : dstBits = 8 := by omega
              rw [hab] at hluB hvb_lt; rw [hd8] at hdo
              obtain ⟨ev3, res, hr3, he3, h3, hres2, heq, hne, hltu, hlts⟩ :=
                emitCmp_sim hrel2.run hcm hp3 hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitCmp_meta_c hcm
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeCodecVarnode_sim hrel3 hdo hpref h3 (Nat.lt_trans hres2 (by decide)) (fun _ => hres2)
              have hresEq : res = op.eval a.size va vb := by
                have hs := hspec va vb haB
                rcases hkind with rfl | rfl | rfl | rfl
                · rw [heq rfl]; simpa using hs
                · rw [hne rfl]; simpa using hs
                · rw [hltu rfl]; simpa using hs
                · rw [hlts rfl]; simpa using hs
              rw [hresEq] at hwr_ok
              exact ⟨sc', g', ev', hw, by simp [hra_ok, hrb_ok, hwr_ok, Except.bind, bind], hrel'⟩
          cases op with
          | INT_ADD =>
            have hw' : dst.size = a.size ∧ a.size = b.size := by simpa [Codec.Binary.widths] using hw
            exact hbinSame "Iop_Add" (fun va vb => (va + vb) % Vex.bitMod aBits) false
              (by simpa [Except.bind, bind, pure, Except.pure] using hb) hw'
              (fun nm va vb hop haB _ _ => by
                have hmod : Vex.bitMod aBits = Codec.modulus a.size := by simp [Vex.bitMod, Codec.modulus, haB]
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨evalOp_add8 va vb, Nat.mod_lt _ (by decide), (fun h => by cases h), by simp [Codec.Binary.eval, hmod]⟩
                · exact ⟨evalOp_add32 va vb, Nat.mod_lt _ (by decide), (fun h => by cases h), by simp [Codec.Binary.eval, hmod]⟩
                · exact ⟨evalOp_add64 va vb, Nat.mod_lt _ (by decide), (fun h => by cases h), by simp [Codec.Binary.eval, hmod]⟩)
          | INT_SUB =>
            have hw' : dst.size = a.size ∧ a.size = b.size := by simpa [Codec.Binary.widths] using hw
            exact hbinSame "Iop_Sub" (fun va vb => (va + Vex.bitMod aBits - vb) % Vex.bitMod aBits) false
              (by simpa [Except.bind, bind, pure, Except.pure] using hb) hw'
              (fun nm va vb hop haB _ _ => by
                have hmod : Vex.bitMod aBits = Codec.modulus a.size := by simp [Vex.bitMod, Codec.modulus, haB]
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨evalOp_sub8 va vb, Nat.mod_lt _ (by decide), (fun h => by cases h), by simp [Codec.Binary.eval, hmod]⟩
                · exact ⟨evalOp_sub32 va vb, Nat.mod_lt _ (by decide), (fun h => by cases h), by simp [Codec.Binary.eval, hmod]⟩
                · exact ⟨evalOp_sub64 va vb, Nat.mod_lt _ (by decide), (fun h => by cases h), by simp [Codec.Binary.eval, hmod]⟩)
          | INT_MULT =>
            have hw' : dst.size = a.size ∧ a.size = b.size := by simpa [Codec.Binary.widths] using hw
            exact hbinSame "Iop_Mul" (fun va vb => (va * vb) % Vex.bitMod aBits) false
              (by simpa [Except.bind, bind, pure, Except.pure] using hb) hw'
              (fun nm va vb hop haB _ _ => by
                have hmod : Vex.bitMod aBits = Codec.modulus a.size := by simp [Vex.bitMod, Codec.modulus, haB]
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨evalOp_mul8 va vb, Nat.mod_lt _ (by decide), (fun h => by cases h), by simp [Codec.Binary.eval, hmod]⟩
                · exact ⟨evalOp_mul32 va vb, Nat.mod_lt _ (by decide), (fun h => by cases h), by simp [Codec.Binary.eval, hmod]⟩
                · exact ⟨evalOp_mul64 va vb, Nat.mod_lt _ (by decide), (fun h => by cases h), by simp [Codec.Binary.eval, hmod]⟩)
          | INT_AND =>
            have hw' : dst.size = a.size ∧ a.size = b.size := by simpa [Codec.Binary.widths] using hw
            exact hbinSame "Iop_And" (fun va vb => va &&& vb) (aBits == 8 && (aBool || bBool))
              (by simpa [Except.bind, bind, pure, Except.pure] using hb) hw'
              (fun nm va vb hop _ hva hvb => by
                have hbool_and : (aBits == 8 && (aBool || bBool)) = true → (aBool = true → va < 2) → (bBool = true → vb < 2) → va &&& vb < 2 := by
                  intro h ha hb'
                  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
                  rcases h.2 with h1 | h2
                  · have := Nat.and_le_left (n := va) (m := vb); have := ha h1; omega
                  · have := Nat.and_le_right (n := va) (m := vb); have := hb' h2; omega
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨evalOp_and8 va vb, Nat.and_lt_two_pow _ hvb, hbool_and, rfl⟩
                · exact ⟨evalOp_and32 va vb, Nat.and_lt_two_pow _ hvb, hbool_and, rfl⟩
                · exact ⟨evalOp_and64 va vb, Nat.and_lt_two_pow _ hvb, hbool_and, rfl⟩)
          | INT_OR =>
            have hw' : dst.size = a.size ∧ a.size = b.size := by simpa [Codec.Binary.widths] using hw
            exact hbinSame "Iop_Or" (fun va vb => va ||| vb) (aBits == 8 && aBool && bBool)
              (by simpa [Except.bind, bind, pure, Except.pure] using hb) hw'
              (fun nm va vb hop _ hva hvb => by
                have hbool_or : (aBits == 8 && aBool && bBool) = true → (aBool = true → va < 2) → (bBool = true → vb < 2) → va ||| vb < 2 := by
                  intro h ha hb'
                  simp only [Bool.and_eq_true] at h
                  exact Nat.or_lt_two_pow (n := 1) (ha h.1.2) (hb' h.2)
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨evalOp_or8 va vb, Nat.or_lt_two_pow hva hvb, hbool_or, rfl⟩
                · exact ⟨evalOp_or32 va vb, Nat.or_lt_two_pow hva hvb, hbool_or, rfl⟩
                · exact ⟨evalOp_or64 va vb, Nat.or_lt_two_pow hva hvb, hbool_or, rfl⟩)
          | INT_XOR =>
            have hw' : dst.size = a.size ∧ a.size = b.size := by simpa [Codec.Binary.widths] using hw
            exact hbinSame "Iop_Xor" (fun va vb => va ^^^ vb) (aBits == 8 && aBool && bBool)
              (by simpa [Except.bind, bind, pure, Except.pure] using hb) hw'
              (fun nm va vb hop _ hva hvb => by
                have hbool_xor : (aBits == 8 && aBool && bBool) = true → (aBool = true → va < 2) → (bBool = true → vb < 2) → va ^^^ vb < 2 := by
                  intro h ha hb'
                  simp only [Bool.and_eq_true] at h
                  exact Nat.xor_lt_two_pow (n := 1) (ha h.1.2) (hb' h.2)
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨evalOp_xor8 va vb, Nat.xor_lt_two_pow hva hvb, hbool_xor, rfl⟩
                · exact ⟨evalOp_xor32 va vb, Nat.xor_lt_two_pow hva hvb, hbool_xor, rfl⟩
                · exact ⟨evalOp_xor64 va vb, Nat.xor_lt_two_pow hva hvb, hbool_xor, rfl⟩)
          | INT_RIGHT =>
            dsimp only at hb
            cases hsh : e2.emitShift "Iop_Shr" aBits aTmp bBits bTmp with
            | error _ => simp [hsh] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩; simp only [hsh, pure, Except.pure] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitShift_prefix hsh) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              obtain ⟨ev3, hr3, he3, h3⟩ :=
                emitShift_sim hrel2.run hsh hp3 (Or.inl rfl) hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitShift_meta_c hsh
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              simp only [Codec.Binary.widths, beq_iff_eq] at hw
              have hda : dstBits = aBits := by omega
              rw [hda] at hb
              simp only [beq_self_eq_true, ↓reduceIte] at h3
              have hres_lt : (if vb < aBits then va / 2 ^ vb else 0) < Vex.bitMod aBits := by
                by_cases hlt : vb < aBits
                · simp only [hlt, ↓reduceIte]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva_lt
                · simp only [hlt, ↓reduceIte, Vex.bitMod]; exact Nat.two_pow_pos aBits
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeCodecVarnode_sim hrel3 hb hpref h3 hres_lt (fun hc => by cases hc)
              rw [haB] at hwr_ok
              exact ⟨sc', g', ev', by simp [Codec.Binary.widths, hw],
                by simp [hra_ok, hrb_ok, Codec.Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_LEFT =>
            dsimp only at hb
            cases hsh : e2.emitShift "Iop_Shl" aBits aTmp bBits bTmp with
            | error _ => simp [hsh] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩; simp only [hsh, pure, Except.pure] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitShift_prefix hsh) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              obtain ⟨ev3, hr3, he3, h3⟩ :=
                emitShift_sim hrel2.run hsh hp3 (Or.inr rfl) hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitShift_meta_c hsh
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              simp only [Codec.Binary.widths, beq_iff_eq] at hw
              have hda : dstBits = aBits := by omega
              rw [hda] at hb
              simp only [show ("Iop_Shl" == "Iop_Shr") = false from rfl, Bool.false_eq_true, ↓reduceIte] at h3
              have hres_lt : (if vb < aBits then (va * 2 ^ vb) % Vex.bitMod aBits else 0) < Vex.bitMod aBits := by
                by_cases hlt : vb < aBits
                · simp only [hlt, ↓reduceIte]; exact Nat.mod_lt _ (Nat.two_pow_pos aBits)
                · simp only [hlt, ↓reduceIte, Vex.bitMod]; exact Nat.two_pow_pos aBits
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeCodecVarnode_sim hrel3 hb hpref h3 hres_lt (fun hc => by cases hc)
              have hmod : Vex.bitMod aBits = Codec.modulus a.size := by simp [Vex.bitMod, Codec.modulus, haB]
              rw [hmod, haB] at hwr_ok
              exact ⟨sc', g', ev', by simp [Codec.Binary.widths, hw],
                by simp [hra_ok, hrb_ok, Codec.Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_EQUAL =>
            exact hbinCmp "EQ" (by simpa [Except.bind, bind, pure, Except.pure] using hb)
              (by simpa [Codec.Binary.widths] using hw) (Or.inl rfl) (fun _ _ _ => rfl)
          | INT_NOTEQUAL =>
            exact hbinCmp "NE" (by simpa [Except.bind, bind, pure, Except.pure] using hb)
              (by simpa [Codec.Binary.widths] using hw) (Or.inr (Or.inl rfl)) (fun _ _ _ => rfl)
          | INT_LESS =>
            exact hbinCmp "LTU" (by simpa [Except.bind, bind, pure, Except.pure] using hb)
              (by simpa [Codec.Binary.widths] using hw) (Or.inr (Or.inr (Or.inl rfl))) (fun _ _ _ => rfl)
          | INT_SLESS =>
            exact hbinCmp "LTS" (by simpa [Except.bind, bind, pure, Except.pure] using hb)
              (by simpa [Codec.Binary.widths] using hw) (Or.inr (Or.inr (Or.inr rfl)))
              (fun va vb haB => by simp only [Codec.Binary.eval]; rw [haB]; rfl)
          | INT_CARRY =>
            dsimp only at hb
            cases hca : e2.emitCarry aBits aTmp bTmp with
            | error _ => simp [hca] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩; simp only [hca, pure, Except.pure] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitCarry_prefix hca) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Codec.Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hd8 : dstBits = 8 := by omega
              rw [hab] at hluB hvb_lt; rw [hd8] at hb
              obtain ⟨ev3, hr3, he3, h3⟩ := emitCarry_sim hrel2.run hca hp3 hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitCarry_meta_c hca
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              have hres2 : (if Vex.bitMod aBits ≤ va + vb then 1 else 0) < 2 := by
                by_cases h : Vex.bitMod aBits ≤ va + vb <;> simp [h]
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeCodecVarnode_sim hrel3 hb hpref h3 (Nat.lt_trans hres2 (by decide)) (fun _ => hres2)
              have hmod : Vex.bitMod aBits = Codec.modulus a.size := by simp [Vex.bitMod, Codec.modulus, haB]
              rw [hmod] at hwr_ok
              exact ⟨sc', g', ev', by simp [Codec.Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Codec.Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_SCARRY =>
            dsimp only at hb
            cases hsc : e2.emitSCarry aBits aTmp bTmp with
            | error _ => simp [hsc] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩; simp only [hsc, pure, Except.pure] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitSCarry_prefix hsc) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Codec.Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hd8 : dstBits = 8 := by omega
              rw [hab] at hluB hvb_lt; rw [hd8] at hb
              obtain ⟨ev3, hr3, he3, h3⟩ := emitSCarry_sim hrel2.run hsc hp3 hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitSCarry_meta_c hsc
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              have hres2 : (if (BitVec.ofNat aBits va).saddOverflow (BitVec.ofNat aBits vb) then 1 else 0) < 2 := by
                cases (BitVec.ofNat aBits va).saddOverflow (BitVec.ofNat aBits vb) <;> decide
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeCodecVarnode_sim hrel3 hb hpref h3 (Nat.lt_trans hres2 (by decide)) (fun _ => hres2)
              rw [haB] at hwr_ok
              exact ⟨sc', g', ev', by simp [Codec.Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Codec.Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_SBORROW =>
            dsimp only at hb
            cases hsb : e2.emitSBorrow aBits aTmp bTmp with
            | error _ => simp [hsb] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩; simp only [hsb, pure, Except.pure] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitSBorrow_prefix hsb) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Codec.Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hd8 : dstBits = 8 := by omega
              rw [hab] at hluB hvb_lt; rw [hd8] at hb
              obtain ⟨ev3, hr3, he3, h3⟩ := emitSBorrow_sim hrel2.run hsb hp3 hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitSBorrow_meta_c hsb
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              have hres2 : (if (BitVec.ofNat aBits va).ssubOverflow (BitVec.ofNat aBits vb) then 1 else 0) < 2 := by
                cases (BitVec.ofNat aBits va).ssubOverflow (BitVec.ofNat aBits vb) <;> decide
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeCodecVarnode_sim hrel3 hb hpref h3 (Nat.lt_trans hres2 (by decide)) (fun _ => hres2)
              rw [haB] at hwr_ok
              exact ⟨sc', g', ev', by simp [Codec.Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Codec.Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | BOOL_OR =>
            simp only [pure, Except.pure] at hb
            let s1 := e2.freshTmp 8 (.op "Iop_Or8" [.tmp aTmp, .tmp bTmp])
            let s2 := s1.2.freshTmp 1 (.op "Iop_CmpNE8" [.tmp s1.1, .const 8 0])
            let s3 := s2.2.freshTmp 8 (.op "Iop_1Uto8" [.tmp s2.1])
            have hp3 : s3.2.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hb) hpref
            have hp2 : s2.2.types <+: types := List.IsPrefix.trans (by simp [s3, Emit.freshTmp]) hp3
            have hp1 : s1.2.types <+: types := List.IsPrefix.trans (by simp [s2, Emit.freshTmp]) hp2
            have hp0 : e2.types <+: types := List.IsPrefix.trans (by simp [s1, Emit.freshTmp]) hp1
            obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
              hreadBoth hp0
            simp only [Codec.Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
            have ha8 : aBits = 8 := by omega
            have hb8 : bBits = 8 := by omega
            have hd8 : dstBits = 8 := by omega
            subst ha8; subst hb8; rw [hd8] at hb
            have hor_lt : (va ||| vb) < 256 := Nat.or_lt_two_pow hva_lt hvb_lt
            obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hrel2.run hp1 rfl hor_lt
              (evalExpr_op2 (evalExpr_tmp hluA) (evalExpr_tmp hluB) (evalOp_or8 va vb))
            have hne2 : (if (va ||| vb) != 0 then 1 else 0) < 2 := by
              by_cases h : (va ||| vb) = 0 <;> simp [h]
            obtain ⟨ev4, hr4, he4, h4⟩ := freshTmp_step hr3 hp2 rfl hne2
              (evalExpr_op2 (evalExpr_tmp h3) (evalExpr_const rfl (by decide)) (evalOp_cmpNE8 _ 0))
            have hmod_lt : (if ((va ||| vb) != 0) = true then 1 else 0) % 2 < 256 :=
              Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
            obtain ⟨ev5, hr5, he5, h5⟩ := freshTmp_step hr4 hp3 rfl hmod_lt
              (evalExpr_op1 (evalExpr_tmp h4) (evalOp_1Uto8 _))
            rw [Nat.mod_eq_of_lt hne2] at h5
            have hle1 : e2.types.length ≤ s1.2.types.length := by simp [s1, Emit.freshTmp]
            have hle2 : s1.2.types.length ≤ s2.2.types.length := by simp [s2, Emit.freshTmp]
            have hrel5 := hrel2.extEnv hr5 (envExtends_trans hle1 he3 (envExtends_trans hle2 he4 he5)) rfl rfl rfl rfl rfl rfl rfl
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeCodecVarnode_sim hrel5 hb hpref h5 (Nat.lt_trans hne2 (by decide)) (fun _ => hne2)
            have hor_eq : (if ((va ||| vb) != 0) = true then 1 else 0) = if va = 0 ∧ vb = 0 then 0 else 1 := by
              by_cases h : va = 0 ∧ vb = 0
              · rcases h with ⟨rfl, rfl⟩; rfl
              · have hnz : va ||| vb ≠ 0 := by
                  intro h0
                  have ha0 : va = 0 := by
                    apply Nat.eq_of_testBit_eq; intro i
                    have := congrArg (·.testBit i) h0
                    simp [Nat.testBit_or, Nat.zero_testBit] at this ⊢; exact this.1
                  have hb0 : vb = 0 := by
                    apply Nat.eq_of_testBit_eq; intro i
                    have := congrArg (·.testBit i) h0
                    simp [Nat.testBit_or, Nat.zero_testBit] at this ⊢; exact this.2
                  exact h ⟨ha0, hb0⟩
                simp [h, bne_iff_ne, hnz]
            rw [hor_eq] at hwr_ok
            exact ⟨sc', g', ev', by simp [Codec.Binary.widths, hw.1.1, hw.1.2, hw.2],
              by simp [hra_ok, hrb_ok, Codec.Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
  · simp [hw, throw, throwThe, MonadExceptOf.throw] at hb

/-! ## Instruction-body, single-instruction, packet, and multi-step simulation -/

/-- Exact postcondition for `emitCodecOps_sim`: simultaneously captures forward `.ok`
preservation, exact memory-fault correspondence (`.error f ↔ .error (.mem f)`), and
backward `.ok` reflection. -/
def CodecOpsSimPost (l : Layout) (types : List Nat) (nextTarget : Nat)
    (ops : List Codec.Op) (e' : Emit) (g0 : Vex.Guest) (s0 : State)
    (gres : Except Codec.Fault Codec.Flow) : Prop :=
  match gres with
  | .error f =>
    Vex.execStmts .withMemory l types e'.stmts g0 [] s0 = .error (.mem f)
  | .ok (.done _ _) => False
  | .ok (.next pc' r' s') =>
    ∃ g', CodecGuestRel r' g' ∧
      ((pc' = nextTarget ∧ ∃ env',
          Vex.execStmts .withMemory l types e'.stmts g0 [] s0 = .ok (.inl (g', env', s')) ∧
          (∀ id w v, (id, w, v) ∈ env' → id < e'.types.length)) ∨
       (pc' ∈ codecOpTargets ops ∧
        Vex.execStmts .withMemory l types e'.stmts g0 [] s0 = .ok (.inr (.next pc' g' s'))))

theorem emitCodecOps_sim {l : Layout} {types : List Nat} {ft nextTarget : Nat}
    {ops : List Codec.Op} {sc : Codec.Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    (hrel : CodecEmitRel l types sc e g0 g env s0 s)
    (hemit : emitCodecOps ft ops e = .ok (e', nextTarget))
    (hpref : e'.types <+: types) :
    CodecOpsSimPost l types nextTarget ops e' g0 s0 (Codec.executeOps l ft ops sc s) := by
  induction ops generalizing sc e g env s with
  | nil =>
    cases hemit
    let fl : Vex.Flags := ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩
    have hdirty_bn : e.flagsDirty = true →
        Vex.lookupTemp env e.curCF = .ok (8, boolNat fl.cf) ∧
        Vex.lookupTemp env e.curPF = .ok (8, boolNat fl.pf) ∧
        Vex.lookupTemp env e.curZF = .ok (8, boolNat fl.zf) ∧
        Vex.lookupTemp env e.curSF = .ok (8, boolNat fl.sf) ∧
        Vex.lookupTemp env e.curOF = .ok (8, boolNat fl.of_) := by
      intro hd
      obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty hd
      simpa [fl, boolNat_beq1_c hrel.cf_lt, boolNat_beq1_c hrel.pf_lt, boolNat_beq1_c hrel.zf_lt,
        boolNat_beq1_c hrel.sf_lt, boolNat_beq1_c hrel.of_lt] using ⟨c1, c2, c3, c4, c5⟩
    obtain ⟨g', ev', hr', _, hrax, hrcx, hrdx, hrsp, hrsi, hrdi, hr8, hr9, hcc', hfl', _⟩ :=
      flushFlags_sim hrel.run hpref hrel.ccBounds hrel.flagsClean hdirty_bn
    exact ⟨g',
      ⟨hrdi.trans hrel.rdi_eq, hrsi.trans hrel.rsi_eq, hrsp.trans hrel.rsp_eq,
       hrax.trans hrel.rax_eq, hrcx.trans hrel.rcx_eq, hrdx.trans hrel.rdx_eq,
       hr8.trans hrel.r8_eq, hr9.trans hrel.r9_eq,
       hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
       hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hcc', hfl'⟩,
      Or.inl ⟨rfl, ev', hr'.execOk, fun id w v hm => (hr'.envOk id w v hm).1⟩⟩
  | cons op rest ih =>
    cases op with
    | unary uop dst a =>
      unfold emitCodecOps at hemit; simp only [Except.bind, bind] at hemit
      cases hu : emitCodecUnary e uop dst a with
      | error _ => simp [hu] at hemit
      | ok e1 =>
        simp only [hu] at hemit
        have hp1 : e1.types <+: types := List.IsPrefix.trans (emitCodecOps_prefix hemit) hpref
        obtain ⟨sc1, g1, ev1, hw, hstep, hrel1⟩ := emitCodecUnary_sim hrel hu hp1
        have hrec := ih hrel1 hemit
        simp only [Codec.executeOps, hw, ↓reduceIte, Except.bind, bind]
        cases hra : sc.read a with
        | error _ => simp [hra, Except.bind, bind] at hstep
        | ok va =>
          simp only [hra, Except.bind, bind] at hstep ⊢
          simp only [hstep]
          exact hrec
    | binary bop dst a b =>
      unfold emitCodecOps at hemit; simp only [Except.bind, bind] at hemit
      cases hb : emitCodecBinary e bop dst a b with
      | error _ => simp [hb] at hemit
      | ok e1 =>
        simp only [hb] at hemit
        have hp1 : e1.types <+: types := List.IsPrefix.trans (emitCodecOps_prefix hemit) hpref
        obtain ⟨sc1, g1, ev1, hw, hstep, hrel1⟩ := emitCodecBinary_sim hrel hb hp1
        have hrec := ih hrel1 hemit
        simp only [Codec.executeOps, hw, ↓reduceIte, Except.bind, bind]
        cases hra : sc.read a with
        | error _ => simp [hra, Except.bind, bind] at hstep
        | ok va =>
          simp only [hra, Except.bind, bind] at hstep ⊢
          cases hrb : sc.read b with
          | error _ => simp [hrb] at hstep
          | ok vb =>
            simp only [hrb] at hstep ⊢
            simp only [hstep]
            exact hrec
    | LOAD_RAM dst addr =>
      unfold emitCodecOps at hemit; simp only [Except.bind, bind] at hemit
      by_cases hw : (dst.size == 1 && addr.size == 8) = true
      · simp only [hw, ↓reduceIte] at hemit
        cases hra : readCodecVarnode e addr with
        | error _ => simp [hra] at hemit
        | ok ra =>
          rcases ra with ⟨aBits, aTmp, _, e1⟩; simp only [hra] at hemit
          by_cases ha64 : aBits = 64
          · subst ha64; simp only [beq_self_eq_true, ↓reduceIte] at hemit
            let ldPair := e1.freshTmp 8 (.load .le 8 (.tmp aTmp))
            cases hwr : writeCodecVarnode (e1.freshTmp 8 (.load .le 8 (.tmp aTmp))).2 dst 8 (e1.freshTmp 8 (.load .le 8 (.tmp aTmp))).1 false with
            | error _ => simp [hwr] at hemit
            | ok e3 =>
              simp only [hwr] at hemit
              have hp3 : e3.types <+: types := List.IsPrefix.trans (emitCodecOps_prefix hemit) hpref
              have hp2 : ldPair.2.types <+: types := List.IsPrefix.trans (writeCodecVarnode_prefix hwr) hp3
              have hp1 : e1.types <+: types := List.IsPrefix.trans (by simp [ldPair, Emit.freshTmp]) hp2
              obtain ⟨addrVal, ev1, hra_ok, _, _, _, _, hrel1, _, hluA⟩ := readCodecVarnode_sim hrel hra hp1
              unfold Codec.executeOps
              simp only [hw, ↓reduceIte, hra_ok, Except.bind, bind]
              cases hld : Codec.load l s addrVal with
              | error f =>
                dsimp only [CodecOpsSimPost]
                have hstPref : ldPair.2.stmts <+: e'.stmts :=
                  List.IsPrefix.trans (emit_stmts_prefix_of_writeCodecVarnode hwr) (emit_stmts_prefix_of_emitCodecOps hemit)
                obtain ⟨tail, htail⟩ := hstPref
                rw [← htail]
                simp only [ldPair, Emit.freshTmp, List.append_assoc, List.cons_append, List.nil_append]
                exact freshTmp_load8_err hrel1.run hp2 hluA hld
              | ok p =>
                rcases p with ⟨v, s1⟩
                obtain ⟨ev2, hr2, he2, hlu2⟩ := freshTmp_load8_ok hrel1.run hp2 hluA hld
                have hrel2 := hrel1.extEnv hr2 he2 rfl rfl rfl rfl rfl rfl rfl
                obtain ⟨sc3, g3, ev3, hwr_ok, hrel3⟩ :=
                  writeCodecVarnode_sim hrel2 hwr hp3 hlu2 (load_byte_lt256 hld) (fun h => by cases h)
                simp only [hwr_ok]
                exact ih hrel3 hemit
          · have hne : (aBits == 64) = false := beq_false_of_ne ha64
            simp [hne, throw, throwThe, MonadExceptOf.throw] at hemit
      · simp [hw, throw, throwThe, MonadExceptOf.throw] at hemit
    | STORE_RAM addr src =>
      unfold emitCodecOps at hemit; simp only [Except.bind, bind] at hemit
      by_cases ha8 : (addr.size == 8) = true
      · simp only [ha8, ↓reduceIte] at hemit
        by_cases hs18 : (src.size == 1 || src.size == 8) = true
        · simp only [hs18, ↓reduceIte] at hemit
          cases hra : readCodecVarnode e addr with
          | error _ => simp [hra] at hemit
          | ok ra =>
            rcases ra with ⟨aBits, aTmp, _, e1⟩; simp only [hra] at hemit
            by_cases ha64 : aBits = 64
            · subst ha64; simp only [beq_self_eq_true, ↓reduceIte] at hemit
              cases hrs : readCodecVarnode e1 src with
              | error _ => simp [hrs] at hemit
              | ok rs =>
                rcases rs with ⟨sBits, sTmp, _, e2⟩; simp only [hrs] at hemit
                let e3 := e2.addStmt (.store .le (.tmp aTmp) (.tmp sTmp))
                have hp3 : e3.types <+: types := List.IsPrefix.trans (emitCodecOps_prefix hemit) hpref
                have hp2 : e2.types <+: types := by simpa [e3, Emit.addStmt] using hp3
                have hp1 : e1.types <+: types := List.IsPrefix.trans (readCodecVarnode_prefix hrs) hp2
                obtain ⟨addrVal, ev1, hra_ok, _, _, _, _, hrel1, _, hluA⟩ := readCodecVarnode_sim hrel hra hp1
                obtain ⟨srcVal, ev2, hrs_ok, hsB, _, _, _, hrel2, hext2, hluS⟩ := readCodecVarnode_sim hrel1 hrs hp2
                have hluA2 := hext2.preserve hrel1.run hluA
                have hsBits : sBits = 8 ∨ sBits = 64 := by
                  simp only [Bool.or_eq_true, beq_iff_eq] at hs18
                  rcases hs18 with h1 | h8 <;> omega
                have hsDiv : sBits / 8 = src.size := by omega
                unfold Codec.executeOps
                simp only [ha8, ↓reduceIte, hra_ok, hrs_ok, Except.bind, bind]
                cases hst : Codec.store l s addrVal src.size srcVal with
                | error f =>
                  simp only [CodecOpsSimPost]
                  have hstPref : e3.stmts <+: e'.stmts := emit_stmts_prefix_of_emitCodecOps hemit
                  obtain ⟨tail, htail⟩ := hstPref
                  rw [← htail]
                  simp only [e3, Emit.addStmt, List.append_assoc, List.cons_append, List.nil_append]
                  exact storeStmt_err hrel2.run hluA2 hluS hsBits (by rw [hsDiv]; exact hst)
                | ok s1 =>
                  have hr3 := storeStmt_ok hrel2.run hluA2 hluS hsBits (by rw [hsDiv]; exact hst)
                  have hrel3 := hrel2.extEnv hr3 (envExtends_refl e2 ev2) rfl rfl rfl rfl rfl rfl rfl
                  exact ih hrel3 hemit
            · have hne : (aBits == 64) = false := beq_false_of_ne ha64
              simp [hne, throw, throwThe, MonadExceptOf.throw] at hemit
        · simp [hs18, throw, throwThe, MonadExceptOf.throw] at hemit
      · simp [ha8, throw, throwThe, MonadExceptOf.throw] at hemit
    | CBRANCH target cond =>
      cases rest with
      | cons _ _ => cases hemit
      | nil =>
        unfold emitCodecOps at hemit; simp only [Except.bind, bind] at hemit
        by_cases hc1 : (cond.size == 1) = true
        · simp only [hc1, ↓reduceIte] at hemit
          by_cases htlt : target < Vex.bitMod 64
          · simp only [htlt, ↓reduceIte] at hemit
            cases hrc : readCodecVarnode e cond with
            | error _ => simp [hrc] at hemit
            | ok rc =>
              rcases rc with ⟨cBits, cTmp, _, e1⟩
              simp only [hrc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
              rcases hemit with ⟨rfl, rfl⟩
              let e2 := e1.flushFlags
              let g1Pair := e2.freshTmp 1 (.op "Iop_CmpNE8" [.tmp cTmp, .const 8 0])
              have hp3 : g1Pair.2.types <+: types := by simpa [Emit.addStmt] using hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (by simp [g1Pair, Emit.freshTmp]) hp3
              have hp1 : e1.types <+: types := List.IsPrefix.trans (flushFlags_prefix e1) hp2
              obtain ⟨cv, ev1, hrc_ok, hcB, _, hcv_lt, _, hrel1, _, hluC⟩ := readCodecVarnode_sim hrel hrc hp1
              have hc8 : cBits = 8 := by simp only [beq_iff_eq] at hc1; omega
              subst hc8
              let fl : Vex.Flags := ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩
              have hdirty_bn : e1.flagsDirty = true →
                  Vex.lookupTemp ev1 e1.curCF = .ok (8, boolNat fl.cf) ∧
                  Vex.lookupTemp ev1 e1.curPF = .ok (8, boolNat fl.pf) ∧
                  Vex.lookupTemp ev1 e1.curZF = .ok (8, boolNat fl.zf) ∧
                  Vex.lookupTemp ev1 e1.curSF = .ok (8, boolNat fl.sf) ∧
                  Vex.lookupTemp ev1 e1.curOF = .ok (8, boolNat fl.of_) := by
                intro hd
                obtain ⟨c1, c2, c3, c4, c5⟩ := hrel1.flagsDirty hd
                simpa [fl, boolNat_beq1_c hrel1.cf_lt, boolNat_beq1_c hrel1.pf_lt, boolNat_beq1_c hrel1.zf_lt,
                  boolNat_beq1_c hrel1.sf_lt, boolNat_beq1_c hrel1.of_lt] using ⟨c1, c2, c3, c4, c5⟩
              obtain ⟨g2, ev2, hr2, he2, hrax, hrcx, hrdx, hrsp, hrsi, hrdi, hr8, hr9, hcc2, hfl2, _⟩ :=
                flushFlags_sim hrel1.run hp2 hrel1.ccBounds hrel1.flagsClean hdirty_bn
              have hluC2 := he2.preserve hrel1.run hluC
              have hgv2 : (if cv != 0 then 1 else 0) < 2 := by by_cases h : cv = 0 <;> simp [h]
              obtain ⟨ev3, hr3, _, hluG⟩ := freshTmp_step hr2 hp3 rfl hgv2
                (evalExpr_op2 (evalExpr_tmp hluC2) (evalExpr_const rfl (by decide)) (evalOp_cmpNE8 cv 0))
              have hguest : CodecGuestRel sc.regs g2 :=
                ⟨hrdi.trans hrel1.rdi_eq, hrsi.trans hrel1.rsi_eq, hrsp.trans hrel1.rsp_eq,
                 hrax.trans hrel1.rax_eq, hrcx.trans hrel1.rcx_eq, hrdx.trans hrel1.rdx_eq,
                 hr8.trans hrel1.r8_eq, hr9.trans hrel1.r9_eq,
                 hrel1.rdi_lt, hrel1.rsi_lt, hrel1.rsp_lt, hrel1.rax_lt, hrel1.rcx_lt, hrel1.rdx_lt, hrel1.r8_lt, hrel1.r9_lt,
                 hrel1.cf_lt, hrel1.of_lt, hrel1.sf_lt, hrel1.pf_lt, hrel1.zf_lt, hcc2, hfl2⟩
              simp only [Codec.executeOps, hc1, ↓reduceIte, hrc_ok, Except.bind, bind, pure, Except.pure, CodecOpsSimPost]
              have hexit : Vex.execStmts .withMemory l types
                  (g1Pair.2.addStmt (.exit (.tmp g1Pair.1) target "Ijk_Boring" Vex.offRIP)).stmts g0 [] s0 =
                  if (if (cv != 0) = true then 1 else 0) == 1 then
                    .ok (.inr (.next target { g2 with rip := target } s))
                  else
                    .ok (.inl (g2, ev3, s)) := by
                simp only [Emit.addStmt]
                rw [execStmts_append hr3.noExit hr3.execOk]
                dsimp only [g1Pair, e2]
                simp [Vex.execStmts, Vex.evalExpr, htlt, hluG, Except.bind, bind, pure, Except.pure]
              by_cases hcv0 : cv = 0
              · subst hcv0
                simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true, show (0 == 1) = false from rfl] at hexit ⊢
                exact ⟨g2, hguest, Or.inl ⟨trivial, ev3, hexit, fun id w v hm => (hr3.envOk id w v hm).1⟩⟩
              · have hbne : (cv != 0) = true := bne_iff_ne.mpr hcv0
                simp only [hcv0, ↓reduceIte, hbne, beq_self_eq_true] at hexit ⊢
                exact ⟨{ g2 with rip := target }, hguest.withRip target, Or.inr ⟨by simp [codecOpTargets], hexit⟩⟩
          · simp [htlt, throw, throwThe, MonadExceptOf.throw] at hemit
        · simp [hc1, throw, throwThe, MonadExceptOf.throw] at hemit
    | BRANCH target =>
      cases rest with
      | cons _ _ => cases hemit
      | nil =>
        unfold emitCodecOps at hemit; simp only [Except.bind, bind] at hemit
        by_cases htlt : target < Vex.bitMod 64
        · simp only [htlt, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
          rcases hemit with ⟨rfl, rfl⟩
          let fl : Vex.Flags := ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩
          have hdirty_bn : e.flagsDirty = true →
              Vex.lookupTemp env e.curCF = .ok (8, boolNat fl.cf) ∧
              Vex.lookupTemp env e.curPF = .ok (8, boolNat fl.pf) ∧
              Vex.lookupTemp env e.curZF = .ok (8, boolNat fl.zf) ∧
              Vex.lookupTemp env e.curSF = .ok (8, boolNat fl.sf) ∧
              Vex.lookupTemp env e.curOF = .ok (8, boolNat fl.of_) := by
            intro hd
            obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty hd
            simpa [fl, boolNat_beq1_c hrel.cf_lt, boolNat_beq1_c hrel.pf_lt, boolNat_beq1_c hrel.zf_lt,
              boolNat_beq1_c hrel.sf_lt, boolNat_beq1_c hrel.of_lt] using ⟨c1, c2, c3, c4, c5⟩
          obtain ⟨g', ev', hr', _, hrax, hrcx, hrdx, hrsp, hrsi, hrdi, hr8, hr9, hcc', hfl', _⟩ :=
            flushFlags_sim hrel.run hpref hrel.ccBounds hrel.flagsClean hdirty_bn
          simp only [Codec.executeOps, CodecOpsSimPost]
          exact ⟨g',
            ⟨hrdi.trans hrel.rdi_eq, hrsi.trans hrel.rsi_eq, hrsp.trans hrel.rsp_eq,
             hrax.trans hrel.rax_eq, hrcx.trans hrel.rcx_eq, hrdx.trans hrel.rdx_eq,
             hr8.trans hrel.r8_eq, hr9.trans hrel.r9_eq,
             hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
             hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hcc', hfl'⟩,
            Or.inl ⟨trivial, ev', hr'.execOk, fun id w v hm => (hr'.envOk id w v hm).1⟩⟩
        · simp [htlt, throw, throwThe, MonadExceptOf.throw] at hemit
    | RETURN _ => cases hemit

private theorem emitCodecOps_nextTarget_lt {ft nextTarget : Nat} {ops : List Codec.Op} {e0 e' : Emit}
    (hft : ft < Vex.bitMod 64)
    (he : emitCodecOps ft ops e0 = .ok (e', nextTarget)) :
    nextTarget < Vex.bitMod 64 := by
  induction ops generalizing e0 with
  | nil => cases he; exact hft
  | cons op rest ih =>
    cases op with
    | unary uop dst a =>
      unfold emitCodecOps at he; simp only [Except.bind, bind] at he
      cases h1 : emitCodecUnary e0 uop dst a with
      | error _ => simp [h1] at he
      | ok e1 => simp only [h1] at he; exact ih he
    | binary bop dst a b =>
      unfold emitCodecOps at he; simp only [Except.bind, bind] at he
      cases h1 : emitCodecBinary e0 bop dst a b with
      | error _ => simp [h1] at he
      | ok e1 => simp only [h1] at he; exact ih he
    | LOAD_RAM dst addr =>
      unfold emitCodecOps at he; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at he
      split at he
      · cases h1 : readCodecVarnode e0 addr with
        | error _ => simp [h1] at he
        | ok ra =>
          rcases ra with ⟨aBits, aTmp, _, e1⟩; simp only [h1] at he
          split at he
          · cases h2 : writeCodecVarnode (e1.freshTmp 8 (.load .le 8 (.tmp aTmp))).2 dst 8 (e1.freshTmp 8 (.load .le 8 (.tmp aTmp))).1 false with
            | error _ => simp [h2] at he
            | ok e2 => simp only [h2] at he; exact ih he
          · cases he
      · cases he
    | STORE_RAM addr src =>
      unfold emitCodecOps at he; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at he
      split at he
      · split at he
        · cases h1 : readCodecVarnode e0 addr with
          | error _ => simp [h1] at he
          | ok ra =>
            rcases ra with ⟨aBits, aTmp, _, e1⟩; simp only [h1] at he
            split at he
            · cases h2 : readCodecVarnode e1 src with
              | error _ => simp [h2] at he
              | ok rs => simp only [h2] at he; exact ih he
            · cases he
        · cases he
      · cases he
    | CBRANCH target cond =>
      cases rest with
      | cons _ _ => cases he
      | nil =>
        unfold emitCodecOps at he; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at he
        split at he
        · split at he
          · cases h1 : readCodecVarnode e0 cond with
            | error _ => simp [h1] at he
            | ok _ =>
              simp only [h1, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
              rcases he with ⟨_, rfl⟩; exact hft
          · cases he
        · cases he
    | BRANCH t =>
      cases rest with
      | cons _ _ => cases he
      | nil =>
        unfold emitCodecOps at he; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at he
        split at he
        · rename_i ht; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
          rcases he with ⟨_, rfl⟩; exact ht
        · cases he
    | RETURN _ => cases he

private theorem find?_mapM_ok_c {α β : Type} {f : α → Except BridgeError β}
    {p : α → Bool} {q : β → Bool} {xs : List α} {ys : List β}
    (hmap : xs.mapM f = .ok ys)
    (hpred : ∀ a b, f a = .ok b → q b = p a) :
    (xs.find? p = none ∧ ys.find? q = none) ∨
    (∃ a b, xs.find? p = some a ∧ ys.find? q = some b ∧ f a = .ok b) := by
  induction xs generalizing ys with
  | nil => cases hmap; exact Or.inl ⟨rfl, rfl⟩
  | cons a rest ih =>
    simp only [List.mapM_cons, Except.bind, bind, pure, Except.pure] at hmap
    cases hf : f a with
    | error _ => simp [hf] at hmap
    | ok b =>
      simp only [hf] at hmap
      cases hm : rest.mapM f with
      | error _ => simp [hm] at hmap
      | ok bs =>
        simp only [hm, Except.ok.injEq] at hmap
        subst hmap
        rw [List.find?_cons, List.find?_cons, hpred a b hf]
        cases p a
        · exact ih hm
        · exact Or.inr ⟨a, b, rfl, rfl, hf⟩

private theorem emitRun_mark_init_codec {l : Layout} {types : List Nat} {pc size : Nat}
    {g : Vex.Guest} {s : State}
    (hsz1 : 0 < size) (hsz15 : size ≤ 15) (hft : pc + size < Vex.bitMod 64) :
    EmitRun .withMemory l types { stmts := [.mark pc size 0] } g g [] s s := by
  refine ⟨List.nil_prefix, by simp [isExitStmt], ?_, fun _ _ _ hm => by cases hm⟩
  have hnotbad : ¬ ((size = 0 ∨ 15 < size) ∨ Vex.bitMod 64 ≤ pc + size) := by omega
  simp [Vex.execStmts, hnotbad]

/-- Single-instruction simulation for raw `ghidraCodecInstrToVex`. -/
theorem ghidraCodecInstrToVex_addr {i : Codec.Instr} {b : Vex.Raw.Block}
    (htr : ghidraCodecInstrToVex i = .ok b) : b.address = i.pc := by
  unfold ghidraCodecInstrToVex at htr
  simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at htr
  split at htr
  · cases htr
  · split at htr
    · cases htr
    · split at htr
      · simp only [pure, Except.pure, Except.ok.injEq] at htr; subst htr; rfl
      · cases he : emitCodecOps (i.pc + i.size) i.ops { stmts := [.mark i.pc i.size 0] } with
        | error _ => simp [he] at htr
        | ok p => simp only [he, pure, Except.pure, Except.ok.injEq] at htr; subst htr; rfl

theorem ghidraCodecInstrToVex_sim {i : Codec.Instr} {b : Vex.Raw.Block}
    {l : Layout} {r : Codec.Regs} {g : Vex.Guest} {s0 : State}
    (htr : ghidraCodecInstrToVex i = .ok b)
    (hrel : CodecGuestRel r g) :
    match i.step l r s0 with
    | .error f => Vex.execBlock .withMemory l b g s0 = .error (.mem f)
    | .ok (.done r' s') => ∃ g', Vex.execBlock .withMemory l b g s0 = .ok (.done g' s') ∧ CodecGuestRel r' g'
    | .ok (.next pc' r' s') => ∃ g', Vex.execBlock .withMemory l b g s0 = .ok (.next pc' g' s') ∧ CodecGuestRel r' g' := by
  unfold ghidraCodecInstrToVex at htr
  simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at htr
  by_cases hbadSz : (i.size == 0 || i.size > 15) = true
  · simp [hbadSz] at htr
  simp only [hbadSz, Bool.false_eq_true, ↓reduceIte] at htr
  have hsz1 : 0 < i.size := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbadSz; omega
  have hsz15 : i.size ≤ 15 := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbadSz; omega
  by_cases hov : i.pc + i.size ≥ Vex.bitMod 64
  · simp [hov] at htr
  have hft : i.pc + i.size < Vex.bitMod 64 := Nat.lt_of_not_le hov
  simp only [hov, ↓reduceIte] at htr
  split at htr
  · rename_i hopsEq
    simp only [pure, Except.pure, Except.ok.injEq] at htr
    subst htr
    simp only [Codec.Instr.step, hopsEq]
    exact ⟨g, emitRetBlock_exec ⟨hsz1, hsz15⟩, hrel⟩
  · rename_i hnotRet
    cases he : emitCodecOps (i.pc + i.size) i.ops { stmts := [.mark i.pc i.size 0] } with
    | error _ => simp [he] at htr
    | ok p =>
      rcases p with ⟨e', nextTarget⟩
      simp only [he, pure, Except.pure, Except.ok.injEq] at htr
      subst htr
      have hstepEq : i.step l r s0 = Codec.executeOps l (i.pc + i.size) i.ops ⟨r, []⟩ s0 := by
        unfold Codec.Instr.step; split
        · rename_i heq; exact False.elim (hnotRet heq)
        · rfl
      rw [hstepEq]
      have hinit : CodecEmitRel l e'.types ⟨r, []⟩ { stmts := [.mark i.pc i.size 0] } g g [] s0 s0 :=
        ⟨emitRun_mark_init_codec hsz1 hsz15 hft,
         hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
         hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
         hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
         hrel.ccBounds, (fun _ => hrel.flags_ok), (fun hd => by cases hd), fun _ => trivial⟩
      have hntLt := emitCodecOps_nextTarget_lt hft he
      have hpost := emitCodecOps_sim hinit he (List.prefix_refl _)
      cases hgr : Codec.executeOps l (i.pc + i.size) i.ops ⟨r, []⟩ s0 with
      | error f =>
        simp only [hgr, CodecOpsSimPost] at hpost
        simp [Vex.execBlock, hpost, hntLt, Except.bind, bind]
      | ok fl =>
        cases fl with
        | done _ _ => simp [hgr, CodecOpsSimPost] at hpost
        | next pc' r' s' =>
          simp only [hgr, CodecOpsSimPost] at hpost
          obtain ⟨g', hrel', hcase⟩ := hpost
          rcases hcase with ⟨hpcEq, ev', hexSt, _⟩ | ⟨_, hexSt⟩
          · rw [hpcEq]
            refine ⟨{ g' with rip := nextTarget }, ?_, hrel'.withRip nextTarget⟩
            simp [Vex.execBlock, hexSt, hntLt, Except.bind, bind]
          · refine ⟨g', ?_, hrel'⟩
            simp [Vex.execBlock, hexSt, hntLt, Except.bind, bind]

/-- General multi-step semantic preservation & reflection for raw `ghidraCodecToVex`. -/
theorem ghidraCodecToVex_execute_sim {prog : List Codec.Instr} {blocks : List Vex.Raw.Block}
    (htr : ghidraCodecToVex prog = .ok blocks) :
    ∀ (l : Layout) (fuel pc : Nat) (r : Codec.Regs) (g : Vex.Guest) (s0 : State),
      CodecGuestRel r g →
      (∀ r' s', Codec.execute prog l fuel pc r s0 = .ok (r', s') →
        ∃ g', Vex.execute .withMemory blocks l fuel pc g s0 = .ok (g', s') ∧ CodecGuestRel r' g') ∧
      (∀ g' s', Vex.execute .withMemory blocks l fuel pc g s0 = .ok (g', s') →
        ∃ r', Codec.execute prog l fuel pc r s0 = .ok (r', s') ∧ CodecGuestRel r' g') := by
  unfold ghidraCodecToVex at htr; simp only [Except.bind, bind] at htr
  split at htr
  · cases htr
  · cases hd : checkDistinctNat (prog.map (·.pc)) with
    | error _ => simp [hd] at htr
    | ok _ =>
      simp only [hd] at htr
      cases ho : checkNonOverlappingSpans (prog.map fun i => (i.pc, i.size)) with
      | error _ => simp [ho] at htr
      | ok _ =>
        simp only [ho] at htr
        have hfind : ∀ pc,
            (prog.find? (·.pc == pc) = none ∧ blocks.find? (·.address == pc) = none) ∨
            (∃ i b, prog.find? (·.pc == pc) = some i ∧ blocks.find? (·.address == pc) = some b ∧
              ghidraCodecInstrToVex i = .ok b) := by
          intro pc
          exact find?_mapM_ok_c (p := (·.pc == pc)) (q := (·.address == pc)) htr
            (fun i b h => by rw [ghidraCodecInstrToVex_addr h])
        intro l fuel
        induction fuel with
        | zero =>
          intro _ _ _ _ _
          exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        | succ n ih =>
          intro pc r g s0 hrel
          rcases hfind pc with ⟨hp, hb⟩ | ⟨i, b, hp, hb, hf⟩
          · constructor <;> intro _ _ h <;> simp [Codec.execute, Vex.execute, hp, hb, throw, throwThe, MonadExceptOf.throw] at h
          · have hstep := ghidraCodecInstrToVex_sim (l := l) (s0 := s0) hf hrel
            cases hgi : i.step l r s0 with
            | error f =>
              simp only [hgi] at hstep
              constructor
              · intro _ _ h; simp [Codec.execute, hp, hgi, Except.bind, bind] at h
              · intro _ _ h; simp [Vex.execute, hb, hstep, Except.bind, bind] at h
            | ok fl =>
              cases fl with
              | done r1 s1 =>
                simp only [hgi] at hstep
                obtain ⟨g1, hvb, hrel1⟩ := hstep
                constructor
                · intro r' s' h
                  simp only [Codec.execute, hp, hgi, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨g1, by simp [Vex.execute, hb, hvb, Except.bind, bind, pure, Except.pure], hrel1⟩
                · intro g' s' h
                  simp only [Vex.execute, hb, hvb, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨r1, by simp [Codec.execute, hp, hgi, Except.bind, bind, pure, Except.pure], hrel1⟩
              | next pc1 r1 s1 =>
                simp only [hgi] at hstep
                obtain ⟨g1, hvb, hrel1⟩ := hstep
                obtain ⟨hfwd, hbwd⟩ := ih pc1 r1 g1 s1 hrel1
                constructor
                · intro r' s' h
                  simp only [Codec.execute, hp, hgi, Except.bind, bind] at h
                  obtain ⟨g', hve, hrel'⟩ := hfwd r' s' h
                  exact ⟨g', by simp [Vex.execute, hb, hvb, hve, Except.bind, bind], hrel'⟩
                · intro g' s' h
                  simp only [Vex.execute, hb, hvb, Except.bind, bind] at h
                  obtain ⟨r', hge, hrel'⟩ := hbwd g' s' h
                  exact ⟨r', by simp [Codec.execute, hp, hgi, hge, Except.bind, bind], hrel'⟩

/-- General preservation of `Codec.invoke` by raw `ghidraCodecToVex`. -/
theorem ghidraCodecToVex_preserves_ok {prog : List Codec.Instr} {blocks : List Vex.Raw.Block}
    (htr : ghidraCodecToVex prog = .ok blocks)
    {entry : Codec.Entry} {l : Layout} {x out : UInt64} {s0 s' : State} {fuel : Nat}
    (hg : Codec.invoke prog entry l x s0 fuel = .ok (out, s')) :
    Vex.invokeCodec blocks entry l x s0 fuel = .ok (out, s') := by
  unfold Codec.invoke at hg; simp only [Except.bind, bind] at hg
  by_cases hl : l.valid = true
  · simp only [hl, ↓reduceIte] at hg
    cases hex : Codec.execute prog l fuel entry.pc (Codec.initial entry l x) s0 with
    | error _ => simp [hex] at hg
    | ok p =>
      rcases p with ⟨r', sf⟩
      simp only [hex, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      obtain ⟨g', hvex, hrel'⟩ :=
        (ghidraCodecToVex_execute_sim htr l fuel entry.pc _ _ s0 (codecGuestRel_init entry l hl x)).1 r' sf hex
      unfold Vex.invokeCodec
      simp only [hl, ↓reduceIte, hvex, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
      refine ⟨?_, trivial⟩
      unfold Vex.returnedCodec Codec.returned
      rw [hrel'.rax_eq]
      cases entry <;> rfl
  · simp [hl, throw, throwThe, MonadExceptOf.throw] at hg

/-- General reflection of `Vex.invokeCodec` by raw `ghidraCodecToVex`. -/
theorem ghidraCodecToVex_reflects_ok {prog : List Codec.Instr} {blocks : List Vex.Raw.Block}
    (htr : ghidraCodecToVex prog = .ok blocks)
    {entry : Codec.Entry} {l : Layout} {x out : UInt64} {s0 s' : State} {fuel : Nat}
    (hv : Vex.invokeCodec blocks entry l x s0 fuel = .ok (out, s')) :
    Codec.invoke prog entry l x s0 fuel = .ok (out, s') := by
  unfold Vex.invokeCodec at hv; simp only [Except.bind, bind] at hv
  by_cases hl : l.valid = true
  · simp only [hl, ↓reduceIte] at hv
    cases hex : Vex.execute .withMemory blocks l fuel entry.pc (Vex.initialCodec entry l x) s0 with
    | error _ => simp [hex] at hv
    | ok p =>
      rcases p with ⟨g', sf⟩
      simp only [hex, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      obtain ⟨r', hge, hrel'⟩ :=
        (ghidraCodecToVex_execute_sim htr l fuel entry.pc _ _ s0 (codecGuestRel_init entry l hl x)).2 g' sf hex
      unfold Codec.invoke
      simp only [hl, ↓reduceIte, hge, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
      refine ⟨?_, trivial⟩
      unfold Vex.returnedCodec Codec.returned
      rw [hrel'.rax_eq]
      cases entry <;> rfl
  · simp [hl, throw, throwThe, MonadExceptOf.throw] at hv

/-! ## Packet-level simulation for `ghidraCodecPacketToVex` & `ghidraCodecPacketsToVex` -/

theorem ghidraCodecPacketToVex_addr {p : CodecBlockPacket} {b : Vex.Raw.Block}
    (htr : ghidraCodecPacketToVex p = .ok b) : b.address = p.entry := by
  unfold ghidraCodecPacketToVex at htr
  simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at htr
  cases hcm : checkMarkSpans p.entry p.bodyMarks with
  | error _ => simp [hcm] at htr
  | ok bodyLen =>
    simp only [hcm] at htr
    split at htr
    · cases htr
    · cases hr : p.retMark? with
      | none =>
        cases hi : p.instrs with
        | nil => simp [hr, hi] at htr
        | cons body rest =>
          cases rest with
          | cons _ _ => simp [hr, hi] at htr
          | nil =>
            simp only [hr, hi] at htr
            split at htr
            · rename_i hpc
              have hpcEq : body.pc = p.entry := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hpc; exact hpc.1
              split at htr
              · split at htr
                · simp only [pure, Except.pure, Except.ok.injEq] at htr; subst htr; exact hpcEq
                · cases htr
              · cases he : emitCodecOps (p.entry + bodyLen) body.ops { stmts := emitMarkSpans p.bodyMarks } with
                | error _ => simp [he] at htr
                | ok pr => simp only [he, pure, Except.pure, Except.ok.injEq] at htr; subst htr; rfl
            · cases htr
      | some rm =>
        cases hi : p.instrs with
        | nil => simp [hr, hi] at htr
        | cons body rest =>
          cases rest with
          | nil => simp [hr, hi] at htr
          | cons retI rest2 =>
            cases rest2 with
            | cons _ _ => simp [hr, hi] at htr
            | nil =>
              simp only [hr, hi] at htr
              split at htr; · cases htr
              split at htr; · cases htr
              split at htr; · cases htr
              split at htr
              · split at htr
                · cases he : emitCodecOps rm.pc body.ops { stmts := emitMarkSpans p.bodyMarks } with
                  | error _ => simp [he] at htr
                  | ok pr =>
                    simp only [he] at htr
                    split at htr
                    · simp only [pure, Except.pure, Except.ok.injEq] at htr; subst htr; rfl
                    · cases htr
                · cases htr
              · cases htr

theorem ghidraCodecPacketToVex_sim {p : CodecBlockPacket} {b : Vex.Raw.Block}
    {l : Layout} {r : Codec.Regs} {g : Vex.Guest} {s0 : State}
    (htr : ghidraCodecPacketToVex p = .ok b)
    (hrel : CodecGuestRel r g) :
    match p.instrs with
    | [body] =>
      p.retMark? = none ∧ body.pc = p.entry ∧
      match body.step l r s0 with
      | .error f => Vex.execBlock .withMemory l b g s0 = .error (.mem f)
      | .ok (.done r' s') => ∃ g', Vex.execBlock .withMemory l b g s0 = .ok (.done g' s') ∧ CodecGuestRel r' g'
      | .ok (.next pc' r' s') => ∃ g', Vex.execBlock .withMemory l b g s0 = .ok (.next pc' g' s') ∧ CodecGuestRel r' g'
    | [body, retI] =>
      ∃ rm, p.retMark? = some rm ∧ body.pc = p.entry ∧ retI.pc = rm.pc ∧
        retI.ops = [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] ∧
        match body.step l r s0 with
        | .error f => Vex.execBlock .withMemory l b g s0 = .error (.mem f)
        | .ok (.done _ _) => False
        | .ok (.next pc' r' s') =>
          (pc' = rm.pc ∧ ∃ g', Vex.execBlock .withMemory l b g s0 = .ok (.done g' s') ∧ CodecGuestRel r' g') ∨
          (pc' ∈ codecOpTargets body.ops ∧ ∃ g', Vex.execBlock .withMemory l b g s0 = .ok (.next pc' g' s') ∧ CodecGuestRel r' g')
    | _ => False := by
  unfold ghidraCodecPacketToVex at htr
  simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at htr
  cases hcm : checkMarkSpans p.entry p.bodyMarks with
  | error _ => simp [hcm] at htr
  | ok bodyLen =>
    simp only [hcm] at htr
    by_cases hov : p.entry + bodyLen ≥ Vex.bitMod 64
    · simp [hov] at htr
    have hTotalLt : p.entry + bodyLen < Vex.bitMod 64 := Nat.lt_of_not_le hov
    simp only [hov, ↓reduceIte] at htr
    have hInitRel : ∀ types,
        CodecEmitRel l types ⟨r, []⟩ { stmts := emitMarkSpans p.bodyMarks } g g [] s0 s0 := fun types =>
      ⟨⟨List.nil_prefix, emitMarkSpans_noExit p.bodyMarks, emitMarkSpans_exec hcm, fun _ _ _ hm => by cases hm⟩,
       hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
       hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt,
       hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
       hrel.ccBounds, (fun _ => hrel.flags_ok), (fun hd => by cases hd), fun _ => trivial⟩
    cases hr : p.retMark? with
    | none =>
      cases hi : p.instrs with
      | nil => simp [hr, hi] at htr
      | cons body rest =>
        cases rest with
        | cons _ _ => simp [hr, hi] at htr
        | nil =>
          simp only [hr, hi] at htr
          by_cases hpc : (body.pc == p.entry && body.size == bodyLen) = true
          · simp only [hpc, ↓reduceIte] at htr
            have hbodyPc : body.pc = p.entry := by simp only [Bool.and_eq_true, beq_iff_eq] at hpc; exact hpc.1
            have hbodySz : body.size = bodyLen := by simp only [Bool.and_eq_true, beq_iff_eq] at hpc; exact hpc.2
            split at htr
            · rename_i hopsEq
              by_cases hbm : (p.bodyMarks == [⟨body.pc, body.size⟩]) = true
              · simp only [hbm, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at htr
                subst htr
                have hbmEq : p.bodyMarks = [⟨body.pc, body.size⟩] := by simpa using hbm
                have hm : 0 < body.size ∧ body.size ≤ 15 ∧ body.pc + body.size < Vex.bitMod 64 := by
                  rw [hbmEq] at hcm
                  unfold checkMarkSpans checkMarkSpans.go at hcm
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hcm
                  split at hcm; · cases hcm
                  split at hcm; · cases hcm
                  split at hcm; · cases hcm
                  rename_i h1 _ h3
                  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h1
                  exact ⟨by omega, by omega, Nat.lt_of_not_le h3⟩
                refine ⟨rfl, hbodyPc, ?_⟩
                simp only [Codec.Instr.step, hopsEq]
                exact ⟨g, emitRetBlock_exec ⟨hm.1, hm.2.1⟩, hrel⟩
              · simp [hbm] at htr
            · rename_i hnotRet
              cases he : emitCodecOps (p.entry + bodyLen) body.ops { stmts := emitMarkSpans p.bodyMarks } with
              | error _ => simp [he] at htr
              | ok pr =>
                rcases pr with ⟨e', nextTarget⟩
                simp only [he, pure, Except.pure, Except.ok.injEq] at htr; subst htr
                have hstepEq : body.step l r s0 = Codec.executeOps l (p.entry + bodyLen) body.ops ⟨r, []⟩ s0 := by
                  unfold Codec.Instr.step; split
                  · rename_i heq; exact False.elim (hnotRet heq)
                  · rw [hbodyPc, hbodySz]
                have hntLt := emitCodecOps_nextTarget_lt hTotalLt he
                refine ⟨rfl, hbodyPc, ?_⟩
                rw [hstepEq]
                have hpost := emitCodecOps_sim (hInitRel e'.types) he (List.prefix_refl _)
                cases hgr : Codec.executeOps l (p.entry + bodyLen) body.ops ⟨r, []⟩ s0 with
                | error f =>
                  simp only [hgr, CodecOpsSimPost] at hpost
                  simp [Vex.execBlock, hpost, hntLt, Except.bind, bind]
                | ok fl =>
                  cases fl with
                  | done _ _ => simp [hgr, CodecOpsSimPost] at hpost
                  | next pc' r' s' =>
                    simp only [hgr, CodecOpsSimPost] at hpost
                    obtain ⟨g', hrel', hcase⟩ := hpost
                    rcases hcase with ⟨hpcEq, ev', hexSt, _⟩ | ⟨_, hexSt⟩
                    · rw [hpcEq]
                      exact ⟨{ g' with rip := nextTarget }, by simp [Vex.execBlock, hexSt, hntLt, Except.bind, bind], hrel'.withRip nextTarget⟩
                    · exact ⟨g', by simp [Vex.execBlock, hexSt, hntLt, Except.bind, bind], hrel'⟩
          · simp [hpc] at htr
    | some rm =>
      cases hi : p.instrs with
      | nil => simp [hr, hi] at htr
      | cons body rest =>
        cases rest with
        | nil => simp [hr, hi] at htr
        | cons retI rest2 =>
          cases rest2 with
          | cons _ _ => simp [hr, hi] at htr
          | nil =>
            simp only [hr, hi] at htr
            by_cases hrmSz : (rm.len == 0 || rm.len > 15) = true
            · simp [hrmSz] at htr
            simp only [hrmSz, Bool.false_eq_true, ↓reduceIte] at htr
            have hrm1 : 0 < rm.len := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hrmSz; omega
            have hrm15 : rm.len ≤ 15 := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hrmSz; omega
            by_cases hrmPc : (rm.pc != p.entry + bodyLen) = true
            · simp [hrmPc] at htr
            simp only [hrmPc, Bool.false_eq_true, ↓reduceIte] at htr
            have hrmPcEq : rm.pc = p.entry + bodyLen := by simpa using hrmPc
            by_cases hrmOv : rm.pc + rm.len ≥ Vex.bitMod 64
            · simp [hrmOv] at htr
            simp only [hrmOv, ↓reduceIte] at htr
            by_cases hbodyChk : (body.pc == p.entry && body.size == bodyLen) = true
            · simp only [hbodyChk, ↓reduceIte] at htr
              have hbodyPc : body.pc = p.entry := by simp only [Bool.and_eq_true, beq_iff_eq] at hbodyChk; exact hbodyChk.1
              have hbodySz : body.size = bodyLen := by simp only [Bool.and_eq_true, beq_iff_eq] at hbodyChk; exact hbodyChk.2
              by_cases hretChk : (retI.pc == rm.pc && retI.size == rm.len &&
                  retI.ops == [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP]) = true
              · simp only [hretChk, ↓reduceIte] at htr
                have ⟨⟨hretPc, _⟩, hretOpsEq⟩ :
                    (retI.pc = rm.pc ∧ retI.size = rm.len) ∧
                    retI.ops = [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] := by
                  simpa [Bool.and_eq_true, beq_iff_eq] using hretChk
                cases he : emitCodecOps rm.pc body.ops { stmts := emitMarkSpans p.bodyMarks } with
                | error _ => simp [he] at htr
                | ok pr =>
                  rcases pr with ⟨e', nextTarget⟩
                  simp only [he] at htr
                  by_cases hnt : (nextTarget == rm.pc) = true
                  · simp only [hnt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at htr
                    have hntEq : nextTarget = rm.pc := by simpa using hnt
                    subst htr
                    let ap := e'.appendRetSuffix rm.pc rm.len
                    obtain ⟨hretId, htypes, hsplit⟩ := appendRetSuffix_split e' rm.pc rm.len ⟨hrm1, hrm15⟩
                    have hprefBody : e'.types <+: ap.2.types := by
                      simp [ap, Emit.appendRetSuffix, Emit.freshTmp, Emit.putStmt, Emit.addStmt, List.append_assoc]
                    have hnotBodyRet : body.ops ≠ [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] := by
                      intro heq; rw [heq] at he
                      unfold emitCodecOps at he; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at he
                      cases he
                    have hstepEq : body.step l r s0 = Codec.executeOps l rm.pc body.ops ⟨r, []⟩ s0 := by
                      unfold Codec.Instr.step; split
                      · rename_i heq; exact False.elim (hnotBodyRet heq)
                      · rw [hbodyPc, hbodySz, hrmPcEq]
                    refine ⟨rm, rfl, hbodyPc, hretPc, hretOpsEq, ?_⟩
                    rw [hstepEq]
                    have hpost := emitCodecOps_sim (hInitRel ap.2.types) he hprefBody
                    cases hgr : Codec.executeOps l rm.pc body.ops ⟨r, []⟩ s0 with
                    | error f =>
                      simp only [hgr, CodecOpsSimPost] at hpost
                      dsimp only [ap] at hpost
                      rw [htypes] at hpost
                      simp [Vex.execBlock, hretId, htypes, hsplit, hpost, Except.bind, bind]
                    | ok fl =>
                      cases fl with
                      | done _ _ => simp [hgr, CodecOpsSimPost] at hpost
                      | next pc' r' s' =>
                        simp only [hgr, CodecOpsSimPost] at hpost
                        obtain ⟨g', hrel', hcase⟩ := hpost
                        rcases hcase with ⟨hpc', ev', hexSt, hbound⟩ | ⟨hmem, hexSt⟩
                        · left
                          refine ⟨hpc'.trans hntEq, g', ?_, hrel'⟩
                          have hct : Vex.checkRetTemps (e'.types ++ [64, 64, 64, 64]) ev'
                              ⟨rm.pc, rm.len, e'.types.length, e'.types.length + 1, e'.types.length + 2, e'.types.length + 3⟩ = .ok () := by
                            have hf0 : (ev'.find? (·.1 == e'.types.length)).isSome = false := find?_none_of_lt hbound
                            have hf1 : (ev'.find? (·.1 == e'.types.length + 1)).isSome = false :=
                              find?_none_of_lt (bound := e'.types.length + 1) (fun id w v hm => Nat.lt_trans (hbound id w v hm) (by omega))
                            have hf2 : (ev'.find? (·.1 == e'.types.length + 2)).isSome = false :=
                              find?_none_of_lt (bound := e'.types.length + 2) (fun id w v hm => Nat.lt_trans (hbound id w v hm) (by omega))
                            have hf3 : (ev'.find? (·.1 == e'.types.length + 3)).isSome = false :=
                              find?_none_of_lt (bound := e'.types.length + 3) (fun id w v hm => Nat.lt_trans (hbound id w v hm) (by omega))
                            simp [Vex.checkRetTemps, Vex.checkRetTemp, hf0, hf1, hf2, hf3,
                              Except.bind, bind, pure, Except.pure]
                          dsimp only [ap] at hexSt
                          rw [htypes] at hexSt
                          simp [Vex.execBlock, hretId, htypes, hsplit, hexSt, hct, Except.bind, bind, pure, Except.pure]
                        · right
                          refine ⟨hmem, g', ?_, hrel'⟩
                          dsimp only [ap] at hexSt
                          rw [htypes] at hexSt
                          simp [Vex.execBlock, hretId, htypes, hsplit, hexSt, Except.bind, bind]
                  · simp [hnt] at htr
              · simp [hretChk] at htr
            · simp [hbodyChk] at htr

private theorem checkCodecPacketTargetsDisjoint_mem {forbidden : List Nat} {ps : List CodecBlockPacket}
    (h : checkCodecPacketTargetsDisjoint forbidden ps = .ok ()) :
    ∀ p ∈ ps, ∀ body tail, p.instrs = body :: tail →
      (∀ t ∈ codecOpTargets body.ops, ¬ forbidden.contains t = true) ∧
      (p.retMark? = none → ¬ forbidden.contains (body.pc + body.size) = true) := by
  induction ps with
  | nil => intro p hm; cases hm
  | cons p rest ih =>
    unfold checkCodecPacketTargetsDisjoint at h; simp only [Except.bind, bind] at h
    cases h1 : checkTargetsDisjoint forbidden ((p.instrs.map fun i => codecOpTargets i.ops).flatten) with
    | error _ => simp [h1] at h
    | ok _ =>
      simp only [h1] at h
      cases hrm : p.retMark? with
      | none =>
        simp only [hrm, Option.isNone_none, ↓reduceIte] at h
        cases h2 : checkTargetsDisjoint forbidden (p.instrs.map fun i => i.pc + i.size) with
        | error _ => simp [h2] at h
        | ok _ =>
          simp only [h2] at h
          intro q hq body tail hbt
          rcases List.mem_cons.mp hq with rfl | htl
          · refine ⟨?_, ?_⟩
            · intro t ht htrue
              have hf := checkTargetsDisjoint_mem h1 t
                (List.mem_flatten.mpr ⟨codecOpTargets body.ops, by rw [hbt]; simp, ht⟩)
              rw [hf] at htrue; cases htrue
            · intro _ htrue
              have hf := checkTargetsDisjoint_mem h2 (body.pc + body.size) (by rw [hbt]; simp)
              rw [hf] at htrue; cases htrue
          · exact ih h q htl body tail hbt
      | some rm =>
        simp only [hrm, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
        intro q hq body tail hbt
        rcases List.mem_cons.mp hq with rfl | htl
        · refine ⟨?_, fun hnone => by rw [hrm] at hnone; cases hnone⟩
          intro t ht htrue
          have hf := checkTargetsDisjoint_mem h1 t
            (List.mem_flatten.mpr ⟨codecOpTargets body.ops, by rw [hbt]; simp, ht⟩)
          rw [hf] at htrue; cases htrue
        · exact ih h q htl body tail hbt

private theorem codec_executeOps_next_pc {l : Layout} {ft : Nat} {ops : List Codec.Op}
    {sc : Codec.Scratch} {s0 : State} {pc' : Nat} {r' : Codec.Regs} {s' : State}
    (hex : Codec.executeOps l ft ops sc s0 = .ok (.next pc' r' s')) :
    pc' = ft ∨ pc' ∈ codecOpTargets ops := by
  induction ops generalizing sc s0 with
  | nil => cases hex; exact Or.inl rfl
  | cons op rest ih =>
    cases op with
    | unary op dst a =>
      unfold Codec.executeOps at hex; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hex
      split at hex
      · cases h1 : sc.read a with
        | error _ => simp [h1] at hex
        | ok v =>
          simp only [h1] at hex
          cases h2 : sc.write dst (op.eval dst.size a.size v) with
          | error _ => simp [h2] at hex
          | ok sc1 => simp only [h2] at hex; simpa [codecOpTargets] using ih hex
      · cases hex
    | binary op dst a b =>
      unfold Codec.executeOps at hex; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hex
      split at hex
      · cases h1 : sc.read a with
        | error _ => simp [h1] at hex
        | ok va =>
          simp only [h1] at hex
          cases h2 : sc.read b with
          | error _ => simp [h2] at hex
          | ok vb =>
            simp only [h2] at hex
            cases h3 : sc.write dst (op.eval a.size va vb) with
            | error _ => simp [h3] at hex
            | ok sc1 => simp only [h3] at hex; simpa [codecOpTargets] using ih hex
      · cases hex
    | LOAD_RAM dst addr =>
      unfold Codec.executeOps at hex; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hex
      split at hex
      · cases h1 : sc.read addr with
        | error _ => simp [h1] at hex
        | ok av =>
          simp only [h1] at hex
          cases h2 : Codec.load l s0 av with
          | error _ => simp [h2] at hex
          | ok p =>
            simp only [h2] at hex
            cases h3 : sc.write dst p.1 with
            | error _ => simp [h3] at hex
            | ok sc1 => simp only [h3] at hex; simpa [codecOpTargets] using ih hex
      · cases hex
    | STORE_RAM addr src =>
      unfold Codec.executeOps at hex; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hex
      split at hex
      · cases h1 : sc.read addr with
        | error _ => simp [h1] at hex
        | ok av =>
          simp only [h1] at hex
          cases h2 : sc.read src with
          | error _ => simp [h2] at hex
          | ok sv =>
            simp only [h2] at hex
            cases h3 : Codec.store l s0 av src.size sv with
            | error _ => simp [h3] at hex
            | ok s1 => simp only [h3] at hex; simpa [codecOpTargets] using ih hex
      · cases hex
    | CBRANCH target cond =>
      cases rest with
      | cons _ _ => cases hex
      | nil =>
        unfold Codec.executeOps at hex; simp only [Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hex
        split at hex
        · cases h1 : sc.read cond with
          | error _ => simp [h1] at hex
          | ok cv =>
            simp only [h1, pure, Except.pure, Except.ok.injEq, Codec.Flow.next.injEq] at hex
            rcases hex with ⟨hpc', _, _⟩
            by_cases h0 : cv = 0
            · simp [h0] at hpc'; exact Or.inl hpc'.symm
            · simp [h0] at hpc'; exact Or.inr (by simp [codecOpTargets, hpc'])
        · cases hex
    | BRANCH target =>
      cases rest with
      | cons _ _ => cases hex
      | nil =>
        cases hex; exact Or.inr (by simp [codecOpTargets])
    | RETURN _ => cases hex

private theorem checkDistinctNat_find?_c {α : Type} {f : α → Nat} {xs : List α} {a : α}
    (hd : checkDistinctNat (xs.map f) = .ok ()) (hm : a ∈ xs) :
    xs.find? (fun x => f x == f a) = some a := by
  induction xs with
  | nil => cases hm
  | cons y rest ih =>
    simp only [List.map_cons, checkDistinctNat] at hd
    split at hd
    · cases hd
    · rename_i hnot
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · have hne : f y ≠ f a := fun heq => hnot (by rw [List.contains_iff_exists_mem_beq]; exact ⟨f a, List.mem_map_of_mem htl, by simp [heq]⟩)
        have hbf : (f y == f a) = false := beq_false_of_ne hne
        simp only [List.find?_cons, hbf]
        exact ih hd htl

/-- General multi-step semantic preservation & reflection for `ghidraCodecPacketsToVex`:
for any accepted packet list `ps` and any starting PC `pc` not in `internalRetPcs`,
Ghidra execution on `codecPacketsToInstrs ps` and VEX execution on `blocks` agree on
all terminating executions (with `fuelG ≤ fuelV` in the forward direction and
`fuelV + 1 ≤ fuelG` in the reverse direction to account for split `RET` packets). -/
theorem ghidraCodecPacketsToVex_execute_sim {ps : List CodecBlockPacket} {blocks : List Vex.Raw.Block}
    (htr : ghidraCodecPacketsToVex ps = .ok blocks) :
    let internalRetPcs := ps.filterMap fun p => p.retMark?.map (·.pc)
    (∀ (l : Layout) (fuel pc : Nat) (r : Codec.Regs) (g : Vex.Guest) (s0 : State)
       (r' : Codec.Regs) (s' : State),
       ¬ internalRetPcs.contains pc = true →
       CodecGuestRel r g →
       Codec.execute (codecPacketsToInstrs ps) l fuel pc r s0 = .ok (r', s') →
       ∃ g', Vex.execute .withMemory blocks l fuel pc g s0 = .ok (g', s') ∧ CodecGuestRel r' g') ∧
    (∀ (l : Layout) (fuelV fuelG pc : Nat) (r : Codec.Regs) (g : Vex.Guest) (s0 : State)
       (g' : Vex.Guest) (s' : State),
       fuelV + 1 ≤ fuelG →
       ¬ internalRetPcs.contains pc = true →
       CodecGuestRel r g →
       Vex.execute .withMemory blocks l fuelV pc g s0 = .ok (g', s') →
       ∃ r', Codec.execute (codecPacketsToInstrs ps) l fuelG pc r s0 = .ok (r', s') ∧ CodecGuestRel r' g') := by
  unfold ghidraCodecPacketsToVex at htr; simp only [Except.bind, bind] at htr
  by_cases hemp : ps.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw] at htr
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at htr
  cases hdP : checkDistinctNat (ps.map (·.entry)) with
  | error _ => simp [hdP] at htr
  | ok _ =>
    simp only [hdP] at htr
    cases hdF : checkDistinctNat ((codecPacketsToInstrs ps).map (·.pc)) with
    | error _ => rw [hdF] at htr; cases htr
    | ok _ =>
      rw [hdF] at htr
      cases hdisjE : checkTargetsDisjoint (ps.filterMap fun p => p.retMark?.map (·.pc))
          [Codec.Entry.put.pc, Codec.Entry.helper.pc, Codec.Entry.get.pc] with
      | error _ => rw [hdisjE] at htr; cases htr
      | ok _ =>
        rw [hdisjE] at htr
        cases hdisjP : checkCodecPacketTargetsDisjoint (ps.filterMap fun p => p.retMark?.map (·.pc)) ps with
        | error _ => rw [hdisjP] at htr; cases htr
        | ok _ =>
          rw [hdisjP] at htr
          have hPktTr : ∀ p ∈ ps, ∃ b ∈ blocks, ghidraCodecPacketToVex p = .ok b := by
            clear hdP hdF hdisjE hdisjP hemp
            induction ps generalizing blocks with
            | nil => intro p hm; cases hm
            | cons hd tl ih =>
              simp only [List.mapM_cons, Except.bind, bind] at htr
              cases h1 : ghidraCodecPacketToVex hd with
              | error _ => simp [h1] at htr
              | ok b1 =>
                simp only [h1] at htr
                cases h2 : tl.mapM ghidraCodecPacketToVex with
                | error _ => simp [h2] at htr
                | ok rest =>
                  simp only [h2, pure, Except.pure, Except.ok.injEq] at htr; subst htr
                  intro p hm
                  rcases List.mem_cons.mp hm with rfl | htl
                  · exact ⟨b1, by simp, h1⟩
                  · obtain ⟨b, hb, hok⟩ := ih h2 p htl; exact ⟨b, by simp [hb], hok⟩
          have hfindB : ∀ pc,
              (ps.find? (·.entry == pc) = none ∧ blocks.find? (·.address == pc) = none) ∨
              (∃ p b, ps.find? (·.entry == pc) = some p ∧ blocks.find? (·.address == pc) = some b ∧
                ghidraCodecPacketToVex p = .ok b) := fun pc =>
            find?_mapM_ok_c (p := (·.entry == pc)) (q := (·.address == pc)) htr
              (fun p b h => by rw [ghidraCodecPacketToVex_addr h])
          have hEntryNotInternal : ∀ p ∈ ps, ∀ pc,
              ¬ (ps.filterMap fun q => q.retMark?.map (·.pc)).contains pc = true →
              ∀ i ∈ p.instrs, i.pc = pc → p.entry = pc := by
            intro p hp pc hnot i hi hpc
            obtain ⟨b, _, hok⟩ := hPktTr p hp
            have hsim := ghidraCodecPacketToVex_sim (l := {}) (s0 := {}) hok (codecGuestRel_init .put {} (by decide) 0)
            cases hins : p.instrs with
            | nil => rw [hins] at hsim; exact False.elim hsim
            | cons body tail =>
              rw [hins] at hsim hi
              cases tail with
              | nil =>
                rcases List.mem_singleton.mp hi with rfl
                exact hsim.2.1.symm.trans hpc
              | cons retI tail2 =>
                cases tail2 with
                | cons _ _ => exact False.elim hsim
                | nil =>
                  obtain ⟨rm, hrm, hbp, hrp, _, _⟩ := hsim
                  rcases List.mem_cons.mp hi with rfl | h2
                  · exact hbp.symm.trans hpc
                  · rcases List.mem_singleton.mp h2 with rfl
                    exfalso; apply hnot
                    rw [List.contains_iff_exists_mem_beq]
                    exact ⟨rm.pc, List.mem_filterMap.mpr ⟨p, hp, by simp [hrm]⟩, by simp [hrp.symm.trans hpc]⟩
          constructor
          · -- Forward direction: Ghidra -> VEX
            intro l fuel
            induction fuel with
            | zero => intro _ _ _ _ _ _ _ _ h; cases h
            | succ n ih =>
              intro pc r g s0 r' s' hnot hrel hex
              simp only [Codec.execute, Except.bind, bind] at hex
              cases hfi : (codecPacketsToInstrs ps).find? (·.pc == pc) with
              | none => simp [hfi, throw, throwThe, MonadExceptOf.throw] at hex
              | some i =>
                simp only [hfi] at hex
                have hiMem := List.mem_of_find?_eq_some hfi
                have hiPc : i.pc = pc := by simpa [beq_iff_eq] using List.find?_some hfi
                obtain ⟨insList, hinsMem, hiIn⟩ := List.mem_flatten.mp hiMem
                obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hinsMem
                have hpEntry : p.entry = pc := hEntryNotInternal p hpMem pc hnot i hiIn hiPc
                have hfp : ps.find? (·.entry == pc) = some p := by
                  rw [← hpEntry]; exact checkDistinctNat_find?_c hdP hpMem
                rcases hfindB pc with ⟨hfpNone, _⟩ | ⟨p', b, hfp', hfb, hfbMatch⟩
                · rw [hfp] at hfpNone; cases hfpNone
                · rw [hfp] at hfp'; cases hfp'
                  have hsim := ghidraCodecPacketToVex_sim (l := l) (s0 := s0) hfbMatch hrel
                  cases hins : p.instrs with
                  | nil => rw [hins] at hsim; exact False.elim hsim
                  | cons body tail =>
                    rw [hins] at hsim hiIn
                    cases tail with
                    | nil =>
                      rcases List.mem_singleton.mp hiIn with rfl
                      obtain ⟨hrmNone, hbodyPc, hstepSim⟩ := hsim
                      cases hst : i.step l r s0 with
                      | error _ => simp [hst] at hex
                      | ok fl =>
                        simp only [hst] at hex hstepSim
                        cases fl with
                        | done r1 s1 =>
                          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hex
                          rcases hex with ⟨rfl, rfl⟩
                          obtain ⟨g1, hvb, hrel1⟩ := hstepSim
                          exact ⟨g1, by simp [Vex.execute, hfb, hvb, Except.bind, bind, pure, Except.pure], hrel1⟩
                        | next pc1 r1 s1 =>
                          obtain ⟨g1, hvb, hrel1⟩ := hstepSim
                          have hnot1 : ¬ (ps.filterMap fun q => q.retMark?.map (·.pc)).contains pc1 = true := by
                            obtain ⟨hTargets, hFt⟩ := checkCodecPacketTargetsDisjoint_mem hdisjP p hpMem i [] hins
                            have hstepOp : Codec.executeOps l (i.pc + i.size) i.ops ⟨r, []⟩ s0 = .ok (.next pc1 r1 s1) := by
                              unfold Codec.Instr.step at hst; split at hst
                              · cases hst
                              · exact hst
                            rcases codec_executeOps_next_pc hstepOp with rfl | hmem
                            · exact hFt hrmNone
                            · exact hTargets pc1 hmem
                          obtain ⟨g', hve, hrel'⟩ := ih pc1 r1 g1 s1 r' s' hnot1 hrel1 hex
                          exact ⟨g', by simp [Vex.execute, hfb, hvb, hve, Except.bind, bind], hrel'⟩
                    | cons retI tail2 =>
                      cases tail2 with
                      | cons _ _ => exact False.elim hsim
                      | nil =>
                        obtain ⟨rm, hrm, hbodyPc, hretPc, hretOps, hstepSim⟩ := hsim
                        have hiIsBody : i = body := by
                          rcases List.mem_cons.mp hiIn with rfl | h2
                          · rfl
                          · rcases List.mem_singleton.mp h2 with rfl
                            exfalso; apply hnot
                            rw [List.contains_iff_exists_mem_beq]
                            exact ⟨rm.pc, List.mem_filterMap.mpr ⟨p, hpMem, by simp [hrm]⟩, by simp [hretPc.symm.trans hiPc]⟩
                        subst hiIsBody
                        cases hst : i.step l r s0 with
                        | error _ => simp [hst] at hex
                        | ok fl =>
                          simp only [hst] at hex hstepSim
                          cases fl with
                          | done _ _ => exact False.elim hstepSim
                          | next pc1 r1 s1 =>
                            rcases hstepSim with ⟨rfl, g1, hvb, hrel1⟩ | ⟨hmem, g1, hvb, hrel1⟩
                            · cases n with
                              | zero => cases hex
                              | succ m =>
                                have hretFlat : retI ∈ codecPacketsToInstrs ps :=
                                  List.mem_flatten.mpr ⟨p.instrs, List.mem_map_of_mem hpMem, by simp [hins]⟩
                                have hfindRet : (codecPacketsToInstrs ps).find? (·.pc == rm.pc) = some retI := by
                                  rw [← hretPc]; exact checkDistinctNat_find?_c hdF hretFlat
                                have hretStep : retI.step l r1 s1 = .ok (.done r1 s1) := by
                                  simp [Codec.Instr.step, hretOps]
                                simp only [Codec.execute, hfindRet, hretStep, Except.bind, bind, pure, Except.pure,
                                  Except.ok.injEq, Prod.mk.injEq] at hex
                                rcases hex with ⟨rfl, rfl⟩
                                exact ⟨g1, by simp [Vex.execute, hfb, hvb, Except.bind, bind, pure, Except.pure], hrel1⟩
                            · obtain ⟨hTargets, _⟩ := checkCodecPacketTargetsDisjoint_mem hdisjP p hpMem i [retI] hins
                              have hnot1 := hTargets pc1 hmem
                              obtain ⟨g', hve, hrel'⟩ := ih pc1 r1 g1 s1 r' s' hnot1 hrel1 hex
                              exact ⟨g', by simp [Vex.execute, hfb, hvb, hve, Except.bind, bind], hrel'⟩
          · -- Backward direction (reflection): VEX -> Ghidra
            intro l fuelV
            induction fuelV with
            | zero => intro _ _ _ _ _ _ _ _ _ _ h; cases h
            | succ n ih =>
              intro fuelG pc r g s0 g' s' hle hnot hrel hex
              simp only [Vex.execute, Except.bind, bind] at hex
              cases hfb : blocks.find? (·.address == pc) with
              | none => simp [hfb, throw, throwThe, MonadExceptOf.throw] at hex
              | some b =>
                simp only [hfb] at hex
                rcases hfindB pc with ⟨_, hfbNone⟩ | ⟨p, b', hfp, hfb', hfbMatch⟩
                · rw [hfb] at hfbNone; cases hfbNone
                · rw [hfb] at hfb'; cases hfb'
                  have hpMem := List.mem_of_find?_eq_some hfp
                  have hpEntry : p.entry = pc := by simpa [beq_iff_eq] using List.find?_some hfp
                  have hsim := ghidraCodecPacketToVex_sim (l := l) (s0 := s0) hfbMatch hrel
                  cases hins : p.instrs with
                  | nil => rw [hins] at hsim; exact False.elim hsim
                  | cons body tail =>
                    rw [hins] at hsim
                    have hbodyFlat : body ∈ codecPacketsToInstrs ps :=
                      List.mem_flatten.mpr ⟨p.instrs, List.mem_map_of_mem hpMem, by simp [hins]⟩
                    cases tail with
                    | nil =>
                      obtain ⟨hrmNone, hbodyPc, hstepSim⟩ := hsim
                      have hfi : (codecPacketsToInstrs ps).find? (·.pc == pc) = some body := by
                        rw [← hpEntry, ← hbodyPc]; exact checkDistinctNat_find?_c hdF hbodyFlat
                      cases hst : body.step l r s0 with
                      | error f =>
                        simp only [hst] at hstepSim; simp [hstepSim] at hex
                      | ok fl =>
                        simp only [hst] at hstepSim
                        cases fl with
                        | done r1 s1 =>
                          obtain ⟨g1, hvb, hrel1⟩ := hstepSim
                          simp only [hvb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hex
                          rcases hex with ⟨rfl, rfl⟩
                          obtain ⟨fg1, rfl⟩ : ∃ k, fuelG = k + 1 := ⟨fuelG - 1, by omega⟩
                          exact ⟨r1, by simp [Codec.execute, hfi, hst, Except.bind, bind, pure, Except.pure], hrel1⟩
                        | next pc1 r1 s1 =>
                          obtain ⟨g1, hvb, hrel1⟩ := hstepSim
                          simp only [hvb] at hex
                          have hnot1 : ¬ (ps.filterMap fun q => q.retMark?.map (·.pc)).contains pc1 = true := by
                            obtain ⟨hTargets, hFt⟩ := checkCodecPacketTargetsDisjoint_mem hdisjP p hpMem body [] hins
                            have hstepOp : Codec.executeOps l (body.pc + body.size) body.ops ⟨r, []⟩ s0 = .ok (.next pc1 r1 s1) := by
                              unfold Codec.Instr.step at hst; split at hst
                              · cases hst
                              · exact hst
                            rcases codec_executeOps_next_pc hstepOp with rfl | hmem
                            · exact hFt hrmNone
                            · exact hTargets pc1 hmem
                          obtain ⟨fg1, rfl⟩ : ∃ k, fuelG = k + 1 := ⟨fuelG - 1, by omega⟩
                          obtain ⟨r', hge, hrel'⟩ := ih fg1 pc1 r1 g1 s1 g' s' (by omega) hnot1 hrel1 hex
                          exact ⟨r', by simp [Codec.execute, hfi, hst, hge, Except.bind, bind], hrel'⟩
                    | cons retI tail2 =>
                      cases tail2 with
                      | cons _ _ => exact False.elim hsim
                      | nil =>
                        obtain ⟨rm, hrm, hbodyPc, hretPc, hretOps, hstepSim⟩ := hsim
                        have hfi : (codecPacketsToInstrs ps).find? (·.pc == pc) = some body := by
                          rw [← hpEntry, ← hbodyPc]; exact checkDistinctNat_find?_c hdF hbodyFlat
                        cases hst : body.step l r s0 with
                        | error f =>
                          simp only [hst] at hstepSim; simp [hstepSim] at hex
                        | ok fl =>
                          simp only [hst] at hstepSim
                          cases fl with
                          | done _ _ => exact False.elim hstepSim
                          | next pc1 r1 s1 =>
                            rcases hstepSim with ⟨rfl, g1, hvb, hrel1⟩ | ⟨hmem, g1, hvb, hrel1⟩
                            · simp only [hvb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hex
                              rcases hex with ⟨rfl, rfl⟩
                              obtain ⟨fg2, rfl⟩ : ∃ k, fuelG = k + 2 := ⟨fuelG - 2, by omega⟩
                              have hretFlat : retI ∈ codecPacketsToInstrs ps :=
                                List.mem_flatten.mpr ⟨p.instrs, List.mem_map_of_mem hpMem, by simp [hins]⟩
                              have hfindRet : (codecPacketsToInstrs ps).find? (·.pc == rm.pc) = some retI := by
                                rw [← hretPc]; exact checkDistinctNat_find?_c hdF hretFlat
                              have hretStep : retI.step l r1 s1 = .ok (.done r1 s1) := by
                                simp [Codec.Instr.step, hretOps]
                              exact ⟨r1, by simp [Codec.execute, hfi, hst, hfindRet, hretStep, Except.bind, bind, pure, Except.pure], hrel1⟩
                            · simp only [hvb] at hex
                              obtain ⟨hTargets, _⟩ := checkCodecPacketTargetsDisjoint_mem hdisjP p hpMem body [retI] hins
                              have hnot1 := hTargets pc1 hmem
                              obtain ⟨fg1, rfl⟩ : ∃ k, fuelG = k + 1 := ⟨fuelG - 1, by omega⟩
                              obtain ⟨r', hge, hrel'⟩ := ih fg1 pc1 r1 g1 s1 g' s' (by omega) hnot1 hrel1 hex
                              exact ⟨r', by simp [Codec.execute, hfi, hst, hge, Except.bind, bind], hrel'⟩

private theorem ghidraCodecPacketsToVex_entry_not_internal {ps : List CodecBlockPacket}
    {blocks : List Vex.Raw.Block} (htr : ghidraCodecPacketsToVex ps = .ok blocks) (entry : Codec.Entry) :
    ¬ (ps.filterMap fun p => p.retMark?.map (·.pc)).contains entry.pc = true := by
  unfold ghidraCodecPacketsToVex at htr; simp only [Except.bind, bind] at htr
  split at htr; · cases htr
  cases hdP : checkDistinctNat (ps.map (·.entry)) with
  | error _ => simp [hdP] at htr
  | ok _ =>
    simp only [hdP] at htr
    cases hdF : checkDistinctNat ((codecPacketsToInstrs ps).map (·.pc)) with
    | error _ => rw [hdF] at htr; cases htr
    | ok _ =>
      rw [hdF] at htr
      cases hdisjE : checkTargetsDisjoint (ps.filterMap fun p => p.retMark?.map (·.pc))
          [Codec.Entry.put.pc, Codec.Entry.helper.pc, Codec.Entry.get.pc] with
      | error _ => rw [hdisjE] at htr; cases htr
      | ok _ =>
        have hmem : entry.pc ∈ [Codec.Entry.put.pc, Codec.Entry.helper.pc, Codec.Entry.get.pc] := by
          cases entry <;> simp
        have hf := checkTargetsDisjoint_mem hdisjE entry.pc hmem
        intro htrue; rw [hf] at htrue; cases htrue

/-- General preservation of `Codec.invoke` by `ghidraCodecPacketsToVex`. -/
theorem ghidraCodecPacketsToVex_preserves_ok {ps : List CodecBlockPacket} {blocks : List Vex.Raw.Block}
    (htr : ghidraCodecPacketsToVex ps = .ok blocks)
    {entry : Codec.Entry} {l : Layout} {x out : UInt64} {s0 s' : State} {fuel : Nat}
    (hg : Codec.invoke (codecPacketsToInstrs ps) entry l x s0 fuel = .ok (out, s')) :
    Vex.invokeCodec blocks entry l x s0 fuel = .ok (out, s') := by
  unfold Codec.invoke at hg; simp only [Except.bind, bind] at hg
  by_cases hl : l.valid = true
  · simp only [hl, ↓reduceIte] at hg
    cases hex : Codec.execute (codecPacketsToInstrs ps) l fuel entry.pc (Codec.initial entry l x) s0 with
    | error _ => simp [hex] at hg
    | ok p =>
      rcases p with ⟨r', sf⟩
      simp only [hex, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      obtain ⟨g', hvex, hrel'⟩ :=
        (ghidraCodecPacketsToVex_execute_sim htr).1 l fuel entry.pc _ _ s0 r' sf
          (ghidraCodecPacketsToVex_entry_not_internal htr entry)
          (codecGuestRel_init entry l hl x) hex
      unfold Vex.invokeCodec
      simp only [hl, ↓reduceIte, hvex, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
      refine ⟨?_, trivial⟩
      unfold Vex.returnedCodec Codec.returned; rw [hrel'.rax_eq]; cases entry <;> rfl
  · simp [hl, throw, throwThe, MonadExceptOf.throw] at hg

/-- General reflection of `Vex.invokeCodec` by `ghidraCodecPacketsToVex`. -/
theorem ghidraCodecPacketsToVex_reflects_ok {ps : List CodecBlockPacket} {blocks : List Vex.Raw.Block}
    (htr : ghidraCodecPacketsToVex ps = .ok blocks)
    {entry : Codec.Entry} {l : Layout} {x out : UInt64} {s0 s' : State} {fuelV fuelG : Nat}
    (hle : fuelV + 1 ≤ fuelG)
    (hv : Vex.invokeCodec blocks entry l x s0 fuelV = .ok (out, s')) :
    Codec.invoke (codecPacketsToInstrs ps) entry l x s0 fuelG = .ok (out, s') := by
  unfold Vex.invokeCodec at hv; simp only [Except.bind, bind] at hv
  by_cases hl : l.valid = true
  · simp only [hl, ↓reduceIte] at hv
    cases hex : Vex.execute .withMemory blocks l fuelV entry.pc (Vex.initialCodec entry l x) s0 with
    | error _ => simp [hex] at hv
    | ok p =>
      rcases p with ⟨g', sf⟩
      simp only [hex, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      obtain ⟨r', hge, hrel'⟩ :=
        (ghidraCodecPacketsToVex_execute_sim htr).2 l fuelV fuelG entry.pc _ _ s0 g' sf hle
          (ghidraCodecPacketsToVex_entry_not_internal htr entry)
          (codecGuestRel_init entry l hl x) hex
      unfold Codec.invoke
      simp only [hl, ↓reduceIte, hge, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
      refine ⟨?_, trivial⟩
      unfold Vex.returnedCodec Codec.returned; rw [hrel'.rax_eq]; cases entry <;> rfl
  · simp [hl, throw, throwThe, MonadExceptOf.throw] at hv

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

