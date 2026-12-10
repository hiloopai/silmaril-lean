module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateLength
public import Silmaril.Machine.Ghidra.Varint.Thms
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.GhidraToVexCore

/-! # General semantic preservation for `ghidraLengthToVex` (Ghidra `Varint.PCode` → VEX IR)

Proves for *any* Ghidra `List Varint.Instr` accepted by `ghidraLengthToVex` that every
instruction step, flag transition, temporary binding, branch condition, `RET` packet, and
multi-step execution is faithfully preserved by the VEX interpreter. -/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Codec (Layout State)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.GhidraToVex

/-- Exact relational coupling between Ghidra `Varint.Regs` and VEX `Vex.Guest`. -/
structure LengthGuestRel (r : Regs) (g : Vex.Guest) : Prop where
  rdi_eq : g.rdi = r.rdi
  rax_eq : g.rax = r.rax
  rdi_lt : r.rdi < Vex.bitMod 64
  rax_lt : r.rax < Vex.bitMod 64
  cf_lt : r.cf < 2
  of_lt : r.of_ < 2
  sf_lt : r.sf < 2
  pf_lt : r.pf < 2
  zf_lt : r.zf < 2
  ccBounds : CCBounds g
  flags_ok : Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 = .ok
    ⟨r.cf == 1, r.pf == 1, r.zf == 1, r.sf == 1, r.of_ == 1⟩

theorem LengthGuestRel.withRip {r : Regs} {g : Vex.Guest} (h : LengthGuestRel r g) (pc : Nat) :
    LengthGuestRel r { g with rip := pc } :=
  ⟨h.rdi_eq, h.rax_eq, h.rdi_lt, h.rax_lt, h.cf_lt, h.of_lt, h.sf_lt, h.pf_lt, h.zf_lt,
    h.ccBounds, h.flags_ok⟩

theorem lengthGuestRel_init (x : UInt64) :
    LengthGuestRel { rdi := x.toNat } { rdi := x.toNat } :=
  ⟨rfl, rfl, x.toBitVec.isLt,
    show (0 : Nat) < Vex.bitMod 64 from by decide,
    show (0 : Nat) < 2 from by decide,
    show (0 : Nat) < 2 from by decide,
    show (0 : Nat) < 2 from by decide,
    show (0 : Nat) < 2 from by decide,
    show (0 : Nat) < 2 from by decide,
    ⟨show (0 : Nat) < Vex.bitMod 64 from by decide,
      show (0 : Nat) < Vex.bitMod 64 from by decide,
      show (0 : Nat) < Vex.bitMod 64 from by decide,
      show (0 : Nat) < Vex.bitMod 64 from by decide⟩,
    show Vex.evalFlags 0 0 0 = .ok ⟨false, false, false, false, false⟩ from rfl⟩

/-- Per-instruction simulation invariant coupling Ghidra `Scratch` and `GhidraToVex.Emit`. -/
structure LengthEmitRel (types : List Nat) (sc : Scratch) (e : Emit)
    (g0 g : Vex.Guest) (env : Vex.TempEnv) (s0 : State) : Prop where
  run : EmitRun .regOnly {} types e g0 g env s0 s0
  rdi_eq : g.rdi = sc.regs.rdi
  rax_eq : g.rax = sc.regs.rax
  rdi_lt : sc.regs.rdi < Vex.bitMod 64
  rax_lt : sc.regs.rax < Vex.bitMod 64
  cf_lt : sc.regs.cf < 2
  of_lt : sc.regs.of_ < 2
  sf_lt : sc.regs.sf < 2
  pf_lt : sc.regs.pf < 2
  zf_lt : sc.regs.zf < 2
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
  tempsRel : ∀ off,
    match sc.temps.find? (·.1 == off), e.tempMap.find? (·.1 == off) with
    | none, none => True
    | some (_, n, v), some (_, n', tid, isB) =>
      n' = n ∧ (n = 1 ∨ n = 4 ∨ n = 8) ∧ v < Vex.bitMod (8 * n) ∧
      Vex.lookupTemp env tid = .ok (8 * n, v) ∧ (isB = true → v < 2)
    | _, _ => False

private theorem boolNat_beq1 {x : Nat} (hx : x < 2) : boolNat (x == 1) = x := by
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl <;> rfl

theorem LengthEmitRel.extEnv {types : List Nat} {sc : Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env env' : Vex.TempEnv} {s0 : State}
    (h : LengthEmitRel types sc e g0 g env s0)
    (hr' : EmitRun .regOnly {} types e' g0 g env' s0 s0)
    (hext : EnvExtends e env env')
    (htmap : e'.tempMap = e.tempMap)
    (hfd : e'.flagsDirty = e.flagsDirty)
    (hcf : e'.curCF = e.curCF) (hpf : e'.curPF = e.curPF)
    (hzf : e'.curZF = e.curZF) (hsf : e'.curSF = e.curSF) (hof : e'.curOF = e.curOF) :
    LengthEmitRel types sc e' g0 g env' s0 := by
  refine ⟨hr', h.rdi_eq, h.rax_eq, h.rdi_lt, h.rax_lt, h.cf_lt, h.of_lt, h.sf_lt, h.pf_lt, h.zf_lt,
    h.ccBounds, fun hc => h.flagsClean (hfd ▸ hc), ?_, ?_⟩
  · intro hd
    obtain ⟨c1, c2, c3, c4, c5⟩ := h.flagsDirty (hfd ▸ hd)
    rw [hcf, hpf, hzf, hsf, hof]
    exact ⟨hext.preserve h.run c1, hext.preserve h.run c2, hext.preserve h.run c3,
      hext.preserve h.run c4, hext.preserve h.run c5⟩
  · intro off
    rw [htmap]
    have ht := h.tempsRel off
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

/-! ## Prefix lemmas -/

theorem bytesToBits_ok {n bits : Nat} (h : bytesToBits n = .ok bits) :
    (n = 1 ∧ bits = 8) ∨ (n = 4 ∧ bits = 32) ∨ (n = 8 ∧ bits = 64) := by
  unfold bytesToBits at h
  split at h
  · cases h; exact Or.inl ⟨rfl, rfl⟩
  · cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · cases h; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · cases h

theorem bytesToBits_eq_mul {n bits : Nat} (h : bytesToBits n = .ok bits) :
    bits = 8 * n ∧ Vex.validWidth bits = true := by
  rcases bytesToBits_ok h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem readFlag_prefix (e : Emit) (cond : Nat) (getCur : Emit → Nat) :
    e.types <+: (e.readFlag cond getCur).2.types := by
  unfold Emit.readFlag
  cases e.flagsDirty
  · simp [readArchFlag_types]
  · exact List.prefix_refl _

theorem readLengthVarnode_prefix {e e' : Emit} {v : Varnode} {bits tid : Nat} {isB : Bool}
    (h : readLengthVarnode e v = .ok (bits, tid, isB, e')) : e.types <+: e'.types := by
  cases v with
  | RDI | RAX => cases h; simp
  | EAX => cases h; simp
  | CF | PF | ZF | SF | OF =>
    cases h; exact readFlag_prefix e _ _
  | k n x =>
    simp only [readLengthVarnode] at h
    cases hb : bytesToBits n with
    | error _ => simp [hb, Except.bind, bind] at h
    | ok b =>
      simp only [hb, Except.bind, bind] at h
      by_cases hlt : x < Vex.bitMod b
      · simp only [hlt, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, _, rfl⟩
        simp [Emit.freshTmp]
      · simp [hlt, throw, throwThe, MonadExceptOf.throw] at h
  | u off n =>
    simp only [readLengthVarnode] at h
    cases hb : bytesToBits n with
    | error _ => simp [hb, Except.bind, bind] at h
    | ok b =>
      simp only [hb, Except.bind, bind] at h
      cases hf : e.tempMap.find? (·.1 == off) with
      | none => simp [hf] at h
      | some p =>
        simp only [hf] at h
        split at h
        · cases h; exact List.prefix_refl _
        · cases h
  | RSP | RIP => cases h

theorem writeLengthVarnode_prefix {e e' : Emit} {dst : Varnode} {bits tid : Nat} {isB : Bool}
    (h : writeLengthVarnode e dst bits tid isB = .ok e') : e.types <+: e'.types := by
  cases dst with
  | RDI | RAX =>
    simp only [writeLengthVarnode] at h
    split at h
    · cases h; exact List.prefix_refl _
    · cases h
  | EAX =>
    simp only [writeLengthVarnode] at h
    split at h
    · cases h; exact putLow32_prefix e Vex.offRAX tid
    · cases h
  | CF | PF | ZF | SF | OF =>
    simp only [writeLengthVarnode] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ensureFlagsLoaded_prefix e
  | u off n =>
    simp only [writeLengthVarnode] at h
    split at h
    · cases hb : bytesToBits n with
      | error _ => simp [hb, Except.bind, bind] at h
      | ok b =>
        simp only [hb, Except.bind, bind] at h
        split at h
        · cases h; exact List.prefix_refl _
        · cases h
    · cases h
  | k _ _ | RSP | RIP => cases h

theorem emitLengthUnary_prefix {e e' : Emit} {op : Unary} {dst a : Varnode}
    (h : emitLengthUnary e op dst a = .ok e') : e.types <+: e'.types := by
  unfold emitLengthUnary at h
  by_cases hw : op.widths dst.size a.size = true
  · simp only [hw, ↓reduceIte, Except.bind, bind, pure, Except.pure] at h
    cases hb : bytesToBits dst.size with
    | error _ => simp [hb] at h
    | ok db =>
      simp only [hb] at h
      cases hr : readLengthVarnode e a with
      | error _ => simp [hr] at h
      | ok r =>
        rcases r with ⟨aBits, aTmp, aBool, e1⟩
        simp only [hr] at h
        have hp1 := readLengthVarnode_prefix hr
        cases op with
        | COPY =>
          exact List.IsPrefix.trans hp1 (writeLengthVarnode_prefix h)
        | INT_ZEXT =>
          dsimp only at h
          split at h
          · exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeLengthVarnode_prefix h))
          · exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeLengthVarnode_prefix h))
          · exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeLengthVarnode_prefix h))
          · simp [throw, throwThe, MonadExceptOf.throw] at h
        | BOOL_NEGATE =>
          exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeLengthVarnode_prefix h))
        | POPCOUNT =>
          dsimp only at h
          cases hsw : e1.swarPopcount aBits aTmp with
          | error _ => simp [hsw] at h
          | ok p =>
            simp only [hsw] at h
            exact List.IsPrefix.trans hp1 (List.IsPrefix.trans (swarPopcount_prefix hsw) (writeLengthVarnode_prefix h))
  · simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h

theorem emitLengthBinary_prefix {e e' : Emit} {op : Binary} {dst a b : Varnode}
    (h : emitLengthBinary e op dst a b = .ok e') : e.types <+: e'.types := by
  unfold emitLengthBinary at h
  by_cases hw : op.widths dst.size a.size b.size = true
  · simp only [hw, ↓reduceIte, Except.bind, bind, pure, Except.pure] at h
    cases hb : bytesToBits dst.size with
    | error _ => simp [hb] at h
    | ok db =>
      simp only [hb] at h
      cases hra : readLengthVarnode e a with
      | error _ => simp [hra] at h
      | ok ra =>
        rcases ra with ⟨aBits, aTmp, aBool, e1⟩
        simp only [hra] at h
        cases hrb : readLengthVarnode e1 b with
        | error _ => simp [hrb] at h
        | ok rb =>
          rcases rb with ⟨bBits, bTmp, bBool, e2⟩
          simp only [hrb] at h
          have hp12 := List.IsPrefix.trans (readLengthVarnode_prefix hra) (readLengthVarnode_prefix hrb)
          cases op with
          | INT_ADD =>
            dsimp only at h
            cases hop : opForWidth "Iop_Add" aBits with
            | error _ => simp [hop] at h
            | ok nm =>
              simp only [hop] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeLengthVarnode_prefix h))
          | INT_SUB =>
            dsimp only at h
            cases hop : opForWidth "Iop_Sub" aBits with
            | error _ => simp [hop] at h
            | ok nm =>
              simp only [hop] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeLengthVarnode_prefix h))
          | INT_MULT =>
            dsimp only at h
            cases hop : opForWidth "Iop_Mul" aBits with
            | error _ => simp [hop] at h
            | ok nm =>
              simp only [hop] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeLengthVarnode_prefix h))
          | INT_AND =>
            dsimp only at h
            cases hop : opForWidth "Iop_And" aBits with
            | error _ => simp [hop] at h
            | ok nm =>
              simp only [hop] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeLengthVarnode_prefix h))
          | INT_OR =>
            dsimp only at h
            cases hop : opForWidth "Iop_Or" aBits with
            | error _ => simp [hop] at h
            | ok nm =>
              simp only [hop] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (by simp [Emit.freshTmp]) (writeLengthVarnode_prefix h))
          | INT_RIGHT =>
            dsimp only at h
            cases hsh : e2.emitShift "Iop_Shr" aBits aTmp bBits bTmp with
            | error _ => simp [hsh] at h
            | ok p =>
              simp only [hsh] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitShift_prefix hsh) (writeLengthVarnode_prefix h))
          | INT_EQUAL =>
            dsimp only at h
            cases hcm : e2.emitCmp "EQ" aBits aTmp bTmp with
            | error _ => simp [hcm] at h
            | ok p =>
              simp only [hcm] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitCmp_prefix hcm) (writeLengthVarnode_prefix h))
          | INT_NOTEQUAL =>
            dsimp only at h
            cases hcm : e2.emitCmp "NE" aBits aTmp bTmp with
            | error _ => simp [hcm] at h
            | ok p =>
              simp only [hcm] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitCmp_prefix hcm) (writeLengthVarnode_prefix h))
          | INT_SLESS =>
            dsimp only at h
            cases hcm : e2.emitCmp "LTS" aBits aTmp bTmp with
            | error _ => simp [hcm] at h
            | ok p =>
              simp only [hcm] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitCmp_prefix hcm) (writeLengthVarnode_prefix h))
          | INT_CARRY =>
            dsimp only at h
            cases hca : e2.emitCarry aBits aTmp bTmp with
            | error _ => simp [hca] at h
            | ok p =>
              simp only [hca] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitCarry_prefix hca) (writeLengthVarnode_prefix h))
          | INT_SCARRY =>
            dsimp only at h
            cases hsc : e2.emitSCarry aBits aTmp bTmp with
            | error _ => simp [hsc] at h
            | ok p =>
              simp only [hsc] at h
              exact List.IsPrefix.trans hp12 (List.IsPrefix.trans (emitSCarry_prefix hsc) (writeLengthVarnode_prefix h))
  · simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h

theorem emitLengthOps_prefix {ft : Nat} {ops : List Op} {e e' : Emit}
    (h : emitLengthOps ft ops e = .ok e') : e.types <+: e'.types := by
  induction ops generalizing e with
  | nil =>
    cases h; exact flushFlags_prefix e
  | cons op rest ih =>
    cases op with
    | unary uop dst a =>
      simp only [emitLengthOps] at h
      cases hu : emitLengthUnary e uop dst a with
      | error _ => simp [hu, Except.bind, bind] at h
      | ok e1 =>
        simp only [hu, Except.bind, bind] at h
        exact List.IsPrefix.trans (emitLengthUnary_prefix hu) (ih h)
    | binary bop dst a b =>
      simp only [emitLengthOps] at h
      cases hb : emitLengthBinary e bop dst a b with
      | error _ => simp [hb, Except.bind, bind] at h
      | ok e1 =>
        simp only [hb, Except.bind, bind] at h
        exact List.IsPrefix.trans (emitLengthBinary_prefix hb) (ih h)
    | CBRANCH target cond =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
        simp only [emitLengthOps] at h
        by_cases hcsz : (cond.size == 1) = true
        · simp only [hcsz, ↓reduceIte, Except.bind, bind, pure, Except.pure] at h
          by_cases htlt : target < Vex.bitMod 64
          · simp only [htlt, ↓reduceIte] at h
            cases hr : readLengthVarnode e cond with
            | error _ => simp [hr] at h
            | ok rc =>
              rcases rc with ⟨_, cTmp, _, e1⟩
              simp only [hr, Except.ok.injEq] at h
              subst h
              exact List.IsPrefix.trans (readLengthVarnode_prefix hr)
                (List.IsPrefix.trans (flushFlags_prefix e1) (by simp [Emit.addStmt, Emit.freshTmp]))
          · simp [htlt, throw, throwThe, MonadExceptOf.throw] at h
        · simp [hcsz, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
    | LOAD_RAM _ _ | RETURN _ => cases h

/-! ## Simulation of `readLengthVarnode` and `writeLengthVarnode` -/

theorem readLengthVarnode_sim {types : List Nat} {sc : Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 : State}
    {vn : Varnode} {bits tid : Nat} {isB : Bool}
    (hrel : LengthEmitRel types sc e g0 g env s0)
    (hrd : readLengthVarnode e vn = .ok (bits, tid, isB, e'))
    (hpref : e'.types <+: types) :
    ∃ v env', sc.read vn = .ok v ∧
      bits = 8 * vn.size ∧
      Vex.validWidth bits = true ∧
      v < Vex.bitMod bits ∧
      (isB = true → v < 2) ∧
      LengthEmitRel types sc e' g0 g env' s0 ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' tid = .ok (bits, v) := by
  have hreadFlag : ∀ (cond : Nat) (getCur : Emit → Nat) (fval : Nat) (b : Bool),
      cond < Vex.bitMod 64 →
      fval < 2 →
      b = (fval == 1) →
      (e.flagsDirty = true → Vex.lookupTemp env (getCur e) = .ok (8, fval)) →
      Vex.evalCondCode cond ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩ = .ok b →
      (e.readFlag cond getCur).2.types <+: types →
      ∃ env', LengthEmitRel types sc (e.readFlag cond getCur).2 g0 g env' s0 ∧
        EnvExtends e env env' ∧
        Vex.lookupTemp env' (e.readFlag cond getCur).1 = .ok (8, fval) := by
    intro cond getCur fval b hcond hf2 hb hdir hcd hpr
    unfold Emit.readFlag at hpr ⊢
    cases hd : e.flagsDirty with
    | true =>
      simp only [hd, ↓reduceIte] at hpr ⊢
      exact ⟨env, hrel, envExtends_refl e env, hdir hd⟩
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hpr ⊢
      obtain ⟨env', hr', he', hl'⟩ :=
        readArchFlag_sim hrel.run hpr hrel.ccBounds hcond (hrel.flagsClean hd) hcd
      have hbn : boolNat b = fval := by rw [hb]; exact boolNat_beq1 hf2
      rw [hbn] at hl'
      exact ⟨env', hrel.extEnv hr' he' rfl rfl rfl rfl rfl rfl rfl, he', hl'⟩
  cases vn with
  | RDI =>
    cases hrd
    obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hrel.run hpref rfl (hrel.rdi_eq ▸ hrel.rdi_lt)
      (evalExpr_get (off := Vex.offRDI) rfl)
    rw [hrel.rdi_eq] at h1
    exact ⟨sc.regs.rdi, ev1, rfl, rfl, rfl, hrel.rdi_lt, (fun hc => by cases hc),
      hrel.extEnv hr1 he1 rfl rfl rfl rfl rfl rfl rfl, he1, h1⟩
  | RAX =>
    cases hrd
    obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hrel.run hpref rfl (hrel.rax_eq ▸ hrel.rax_lt)
      (evalExpr_get (off := Vex.offRAX) rfl)
    rw [hrel.rax_eq] at h1
    exact ⟨sc.regs.rax, ev1, rfl, rfl, rfl, hrel.rax_lt, (fun hc => by cases hc),
      hrel.extEnv hr1 he1 rfl rfl rfl rfl rfl rfl rfl, he1, h1⟩
  | EAX =>
    cases hrd
    have hp1 : (e.freshTmp 64 (.get Vex.offRAX 64)).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hrel.run hp1 rfl (hrel.rax_eq ▸ hrel.rax_lt)
      (evalExpr_get (off := Vex.offRAX) rfl)
    rw [hrel.rax_eq] at h1
    obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hpref rfl (Nat.mod_lt _ (Nat.two_pow_pos 32))
      (evalExpr_op1 (evalExpr_tmp h1) (evalOp_64to32 _))
    have hext := envExtends_trans (by simp [Emit.freshTmp]) he1 he2
    exact ⟨sc.regs.rax % modulus 4, ev2, rfl, rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos 32),
      (fun hc => by cases hc), hrel.extEnv hr2 hext rfl rfl rfl rfl rfl rfl rfl, hext, h2⟩
  | CF =>
    cases hrd
    obtain ⟨ev', hrel', he', hl'⟩ :=
      hreadFlag Vex.condB (·.curCF) sc.regs.cf (sc.regs.cf == 1) (by decide) hrel.cf_lt rfl
        (fun hd => (hrel.flagsDirty hd).1) rfl hpref
    exact ⟨sc.regs.cf, ev', rfl, rfl, rfl, Nat.lt_trans hrel.cf_lt (by decide), fun _ => hrel.cf_lt, hrel', he', hl'⟩
  | PF =>
    cases hrd
    obtain ⟨ev', hrel', he', hl'⟩ :=
      hreadFlag Vex.condP (·.curPF) sc.regs.pf (sc.regs.pf == 1) (by decide) hrel.pf_lt rfl
        (fun hd => (hrel.flagsDirty hd).2.1) rfl hpref
    exact ⟨sc.regs.pf, ev', rfl, rfl, rfl, Nat.lt_trans hrel.pf_lt (by decide), fun _ => hrel.pf_lt, hrel', he', hl'⟩
  | ZF =>
    cases hrd
    obtain ⟨ev', hrel', he', hl'⟩ :=
      hreadFlag Vex.condZ (·.curZF) sc.regs.zf (sc.regs.zf == 1) (by decide) hrel.zf_lt rfl
        (fun hd => (hrel.flagsDirty hd).2.2.1) rfl hpref
    exact ⟨sc.regs.zf, ev', rfl, rfl, rfl, Nat.lt_trans hrel.zf_lt (by decide), fun _ => hrel.zf_lt, hrel', he', hl'⟩
  | SF =>
    cases hrd
    obtain ⟨ev', hrel', he', hl'⟩ :=
      hreadFlag Vex.condS (·.curSF) sc.regs.sf (sc.regs.sf == 1) (by decide) hrel.sf_lt rfl
        (fun hd => (hrel.flagsDirty hd).2.2.2.1) rfl hpref
    exact ⟨sc.regs.sf, ev', rfl, rfl, rfl, Nat.lt_trans hrel.sf_lt (by decide), fun _ => hrel.sf_lt, hrel', he', hl'⟩
  | OF =>
    cases hrd
    obtain ⟨ev', hrel', he', hl'⟩ :=
      hreadFlag Vex.condO (·.curOF) sc.regs.of_ (sc.regs.of_ == 1) (by decide) hrel.of_lt rfl
        (fun hd => (hrel.flagsDirty hd).2.2.2.2) rfl hpref
    exact ⟨sc.regs.of_, ev', rfl, rfl, rfl, Nat.lt_trans hrel.of_lt (by decide), fun _ => hrel.of_lt, hrel', he', hl'⟩
  | k n x =>
    simp only [readLengthVarnode] at hrd
    cases hb : bytesToBits n with
    | error _ => simp [hb, Except.bind, bind] at hrd
    | ok b =>
      simp only [hb, Except.bind, bind] at hrd
      have ⟨hbmul, hbv⟩ := bytesToBits_eq_mul hb
      by_cases hlt : x < Vex.bitMod b
      · simp only [hlt, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrd
        rcases hrd with ⟨rfl, rfl, rfl, rfl⟩
        have hnmem : n ∈ [1, 4, 8] := by
          rcases bytesToBits_ok hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        have hxmod : x < modulus n := by simpa [modulus, Vex.bitMod, hbmul] using hlt
        obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hrel.run hpref hbv hlt (evalExpr_const hbv hlt)
        refine ⟨x, ev1, by simp [Scratch.read, hnmem, hxmod], hbmul, hbv, hlt, ?_,
          hrel.extEnv hr1 he1 rfl rfl rfl rfl rfl rfl rfl, he1, h1⟩
        intro hisB
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hisB
        exact hisB.2
      · simp [hlt, throw, throwThe, MonadExceptOf.throw] at hrd
  | u off n =>
    simp only [readLengthVarnode] at hrd
    cases hb : bytesToBits n with
    | error _ => simp [hb, Except.bind, bind] at hrd
    | ok b =>
      simp only [hb, Except.bind, bind] at hrd
      have ⟨hbmul, hbv⟩ := bytesToBits_eq_mul hb
      cases hf : e.tempMap.find? (·.1 == off) with
      | none => simp [hf] at hrd
      | some p =>
        rcases p with ⟨off', sz, tid', isB'⟩
        simp only [hf] at hrd
        by_cases hsz : (sz == n) = true
        · simp only [hsz, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrd
          rcases hrd with ⟨rfl, rfl, rfl, rfl⟩
          have hsz' : sz = n := by simpa using hsz
          subst hsz'
          have ht := hrel.tempsRel off
          rw [hf] at ht
          cases hsc : sc.temps.find? (·.1 == off) with
          | none => simp [hsc] at ht
          | some q =>
            rcases q with ⟨off2, sz2, v2⟩
            simp only [hsc] at ht
            obtain ⟨hsz2, _, hv_lt, hlu, hbool⟩ := ht
            subst hsz2
            refine ⟨v2, env, ?_, hbmul, hbv, by simpa [hbmul] using hv_lt, hbool,
              hrel, envExtends_refl e env, by simpa [hbmul] using hlu⟩
            simp [Scratch.read, hsc, pure, Except.pure]
        · simp [hsz, throw, throwThe, MonadExceptOf.throw] at hrd
  | RSP | RIP => cases hrd

theorem writeLengthVarnode_sim {types : List Nat} {sc : Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 : State}
    {dst : Varnode} {bits tid v : Nat} {isB : Bool}
    (hrel : LengthEmitRel types sc e g0 g env s0)
    (hwr : writeLengthVarnode e dst bits tid isB = .ok e')
    (hpref : e'.types <+: types)
    (hlu : Vex.lookupTemp env tid = .ok (bits, v))
    (hv_lt : v < Vex.bitMod bits)
    (hbool : isB = true → v < 2) :
    ∃ sc' g' env', sc.write dst v = .ok sc' ∧
      LengthEmitRel types sc' e' g0 g' env' s0 := by
  cases dst with
  | RDI =>
    simp only [writeLengthVarnode] at hwr
    split at hwr
    · rename_i hb64; cases hwr
      have hb64' : bits = 64 := by simpa using hb64
      subst hb64'
      have hr' := putStmt_sim (offset := Vex.offRDI) hrel.run (by decide) (evalExpr_tmp hlu)
        (g' := { g with rdi := v }) rfl
      refine ⟨{ sc with regs.rdi := v }, { g with rdi := v }, env, rfl, ?_⟩
      exact ⟨hr', rfl, hrel.rax_eq, hv_lt, hrel.rax_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt,
        hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.flagsClean, hrel.flagsDirty, hrel.tempsRel⟩
    · cases hwr
  | RAX =>
    simp only [writeLengthVarnode] at hwr
    split at hwr
    · rename_i hb64; cases hwr
      have hb64' : bits = 64 := by simpa using hb64
      subst hb64'
      have hr' := putStmt_sim (offset := Vex.offRAX) hrel.run (by decide) (evalExpr_tmp hlu)
        (g' := { g with rax := v }) rfl
      refine ⟨{ sc with regs.rax := v }, { g with rax := v }, env, rfl, ?_⟩
      exact ⟨hr', hrel.rdi_eq, rfl, hrel.rdi_lt, hv_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt,
        hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.flagsClean, hrel.flagsDirty, hrel.tempsRel⟩
    · cases hwr
  | EAX =>
    simp only [writeLengthVarnode] at hwr
    split at hwr
    · rename_i hb32; cases hwr
      have hb32' : bits = 32 := by simpa using hb32
      subst hb32'
      let newRax := sc.regs.rax / Vex.bitMod 32 * Vex.bitMod 32 + v
      have hnewRax_lt : newRax < Vex.bitMod 64 := by
        dsimp only [newRax, Vex.bitMod] at hv_lt ⊢
        have hrax := hrel.rax_lt; unfold Vex.bitMod at hrax; omega
      obtain ⟨ev', hr', he'⟩ := putLow32_sim (offset := Vex.offRAX) hrel.run hpref (by decide)
        (oldVal := sc.regs.rax) (by rw [← hrel.rax_eq]; rfl) hrel.rax_lt hlu hv_lt
        (g' := { g with rax := newRax }) rfl
      have hmod4 : modulus 4 = Vex.bitMod 32 := rfl
      refine ⟨{ sc with regs.rax := sc.regs.rax / modulus 4 * modulus 4 + v }, { g with rax := newRax }, ev', rfl, ?_⟩
      refine ⟨hr', hrel.rdi_eq, by simp [newRax, hmod4], hrel.rdi_lt, by simpa [hmod4] using hnewRax_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
        hrel.flagsClean, ?_, ?_⟩
      · intro hd
        obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty hd
        exact ⟨he'.preserve hrel.run c1, he'.preserve hrel.run c2, he'.preserve hrel.run c3,
          he'.preserve hrel.run c4, he'.preserve hrel.run c5⟩
      · intro off
        have ht := hrel.tempsRel off
        cases h1 : sc.temps.find? (·.1 == off) with
        | none =>
          cases h2 : e.tempMap.find? (·.1 == off) with
          | none => simp [Emit.putLow32, Emit.putStmt, Emit.freshTmp, h2]
          | some _ => simp [h1, h2] at ht
        | some _ =>
          cases h2 : e.tempMap.find? (·.1 == off) with
          | none => simp [h1, h2] at ht
          | some _ =>
            simp only [h1, h2, Emit.putLow32, Emit.putStmt, Emit.freshTmp] at ht ⊢
            rcases ht with ⟨hn, hnw, hv, hl, hb⟩
            exact ⟨hn, hnw, hv, he'.preserve hrel.run hl, hb⟩
    · cases hwr
  | CF | PF | ZF | SF | OF =>
    simp only [writeLengthVarnode] at hwr
    split at hwr
    · cases hwr
    · rename_i hne8
      split at hwr
      · cases hwr
      · rename_i hnb
        cases hwr
        have hb8 : bits = 8 := by simpa using hne8
        have hisB : isB = true := by simpa using hnb
        subst hb8
        have hv2 : v < 2 := hbool hisB
        let fl : Vex.Flags := ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩
        have hdirty_bn : e.flagsDirty = true →
            Vex.lookupTemp env e.curCF = .ok (8, boolNat fl.cf) ∧
            Vex.lookupTemp env e.curPF = .ok (8, boolNat fl.pf) ∧
            Vex.lookupTemp env e.curZF = .ok (8, boolNat fl.zf) ∧
            Vex.lookupTemp env e.curSF = .ok (8, boolNat fl.sf) ∧
            Vex.lookupTemp env e.curOF = .ok (8, boolNat fl.of_) := by
          intro hd
          obtain ⟨c1, c2, c3, c4, c5⟩ := hrel.flagsDirty hd
          simpa [fl, boolNat_beq1 hrel.cf_lt, boolNat_beq1 hrel.pf_lt, boolNat_beq1 hrel.zf_lt,
            boolNat_beq1 hrel.sf_lt, boolNat_beq1 hrel.of_lt] using ⟨c1, c2, c3, c4, c5⟩
        obtain ⟨ev', hr', he', hfd', hcf', hpf', hzf', hsf', hof'⟩ :=
          ensureFlagsLoaded_sim hrel.run hpref hrel.ccBounds hrel.flagsClean hdirty_bn
        rw [boolNat_beq1 hrel.cf_lt] at hcf'
        rw [boolNat_beq1 hrel.pf_lt] at hpf'
        rw [boolNat_beq1 hrel.zf_lt] at hzf'
        rw [boolNat_beq1 hrel.sf_lt] at hsf'
        rw [boolNat_beq1 hrel.of_lt] at hof'
        have hlu' := he'.preserve hrel.run hlu
        have htemps' : ∀ off,
            match sc.temps.find? (·.1 == off), e.ensureFlagsLoaded.tempMap.find? (·.1 == off) with
            | none, none => True
            | some (_, n, w), some (_, n', tid', isB') =>
              n' = n ∧ (n = 1 ∨ n = 4 ∨ n = 8) ∧ w < Vex.bitMod (8 * n) ∧
              Vex.lookupTemp ev' tid' = .ok (8 * n, w) ∧ (isB' = true → w < 2)
            | _, _ => False := by
          intro off
          rw [ensureFlagsLoaded_tempMap]
          have ht := hrel.tempsRel off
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
              exact ⟨hn, hnw, hv, he'.preserve hrel.run hl, hb⟩
        have hnotClean : e.ensureFlagsLoaded.flagsDirty = false → False := fun hc => by rw [hfd'] at hc; cases hc
        first
        | exact ⟨{ sc with regs.cf := v }, g, ev', rfl,
            ⟨hr'.congr rfl rfl, hrel.rdi_eq, hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
              hv2, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
              fun hc => False.elim (hnotClean hc),
              fun _ => ⟨hlu', hpf', hzf', hsf', hof'⟩, htemps'⟩⟩
        | exact ⟨{ sc with regs.pf := v }, g, ev', rfl,
            ⟨hr'.congr rfl rfl, hrel.rdi_eq, hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
              hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hv2, hrel.zf_lt, hrel.ccBounds,
              fun hc => False.elim (hnotClean hc),
              fun _ => ⟨hcf', hlu', hzf', hsf', hof'⟩, htemps'⟩⟩
        | exact ⟨{ sc with regs.zf := v }, g, ev', rfl,
            ⟨hr'.congr rfl rfl, hrel.rdi_eq, hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
              hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hv2, hrel.ccBounds,
              fun hc => False.elim (hnotClean hc),
              fun _ => ⟨hcf', hpf', hlu', hsf', hof'⟩, htemps'⟩⟩
        | exact ⟨{ sc with regs.sf := v }, g, ev', rfl,
            ⟨hr'.congr rfl rfl, hrel.rdi_eq, hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
              hrel.cf_lt, hrel.of_lt, hv2, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
              fun hc => False.elim (hnotClean hc),
              fun _ => ⟨hcf', hpf', hzf', hlu', hof'⟩, htemps'⟩⟩
        | exact ⟨{ sc with regs.of_ := v }, g, ev', rfl,
            ⟨hr'.congr rfl rfl, hrel.rdi_eq, hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
              hrel.cf_lt, hv2, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
              fun hc => False.elim (hnotClean hc),
              fun _ => ⟨hcf', hpf', hzf', hsf', hlu'⟩, htemps'⟩⟩
  | u off n =>
    simp only [writeLengthVarnode] at hwr
    by_cases hcond : (off % 8 == 0 && (n == 1 || n == 4 || n == 8)) = true
    · simp only [hcond, ↓reduceIte, Except.bind, bind, pure, Except.pure] at hwr
      cases hb : bytesToBits n with
      | error _ => simp [hb] at hwr
      | ok b =>
        simp only [hb] at hwr
        by_cases hbeq : (bits == b) = true
        · simp only [hbeq, ↓reduceIte, Except.ok.injEq] at hwr
          subst hwr
          have hbeq' : bits = b := by simpa using hbeq
          subst hbeq'
          have ⟨hbmul, _⟩ := bytesToBits_eq_mul hb
          have hnW : n = 1 ∨ n = 4 ∨ n = 8 := by
            rcases bytesToBits_ok hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · left; rfl
            · right; left; rfl
            · right; right; rfl
          have hscCond : (off % 8 == 0 && decide (n ∈ [1, 4, 8])) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond ⊢
            exact ⟨hcond.1, by rcases hnW with rfl | rfl | rfl <;> decide⟩
          refine ⟨{ sc with temps := (off, n, v) :: sc.temps }, g, env,
            by simp only [Scratch.write, hscCond, ↓reduceIte],
            ⟨hrel.run.congr rfl rfl, hrel.rdi_eq, hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
              hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
              hrel.flagsClean, hrel.flagsDirty, ?_⟩⟩
          intro off'
          by_cases heq : off = off'
          · subst heq
            simp only [List.find?, beq_self_eq_true]
            exact ⟨trivial, hnW, by simpa [hbmul] using hv_lt, by simpa [hbmul] using hlu, hbool⟩
          · have hne : (off == off') = false := beq_false_of_ne heq
            simp only [List.find?, hne]
            exact hrel.tempsRel off'
        · simp [hbeq, throw, throwThe, MonadExceptOf.throw] at hwr
    · simp [hcond, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hwr
  | k _ _ | RSP | RIP => cases hwr

/-! ## Simulation of `emitLengthUnary`, `emitLengthBinary`, `emitLengthOps`, and `ghidraLengthInstrToVex` -/

private theorem swarPopcount_meta {e e' : Emit} {inBits tmpId out : Nat}
    (h : e.swarPopcount inBits tmpId = .ok (out, e')) :
    inBits ≤ 64 ∧ e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.swarPopcount at h
  have hW : inBits = 8 ∨ inBits = 32 ∨ inBits = 64 := by
    split at h
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · cases h
  rcases hW with rfl | rfl | rfl <;> (
    cases h
    exact ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem emitLengthUnary_sim {types : List Nat} {sc : Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 : State}
    {op : Unary} {dst a : Varnode}
    (hrel : LengthEmitRel types sc e g0 g env s0)
    (hu : emitLengthUnary e op dst a = .ok e')
    (hpref : e'.types <+: types) :
    ∃ sc' g' env',
      op.widths dst.size a.size = true ∧
      (do
        let v := op.eval a.size (← sc.read a)
        sc.write dst v) = .ok sc' ∧
      LengthEmitRel types sc' e' g0 g' env' s0 := by
  unfold emitLengthUnary at hu
  by_cases hw : op.widths dst.size a.size = true
  · simp only [hw, ↓reduceIte, Except.bind, bind, pure, Except.pure] at hu
    cases hdb : bytesToBits dst.size with
    | error _ => simp [hdb] at hu
    | ok dstBits =>
      simp only [hdb] at hu
      cases hra : readLengthVarnode e a with
      | error _ => simp [hra] at hu
      | ok ra =>
        rcases ra with ⟨aBits, aTmp, aBool, e1⟩
        simp only [hra] at hu
        cases op with
        | COPY =>
          dsimp only at hu
          have hp1 : e1.types <+: types := List.IsPrefix.trans (writeLengthVarnode_prefix hu) hpref
          obtain ⟨va, ev1, hra_ok, haBits, _, hva_lt, haB, hrel1, _, hlu1⟩ :=
            readLengthVarnode_sim hrel hra hp1
          have hdst_eq : dstBits = aBits := by
            have := (bytesToBits_eq_mul hdb).1
            simp only [Unary.widths, beq_iff_eq] at hw
            omega
          subst hdst_eq
          obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
            writeLengthVarnode_sim hrel1 hu hpref hlu1 hva_lt haB
          exact ⟨sc', g', ev', hw, by simp [hra_ok, Unary.eval, hwr_ok, Except.bind, bind], hrel'⟩
        | INT_ZEXT =>
          dsimp only at hu
          have hp_w : ∀ (em : Emit) (w : Nat) (ex : Vex.Raw.Expr),
              writeLengthVarnode (em.freshTmp w ex).2 dst dstBits (em.freshTmp w ex).1 false = .ok e' →
              em.types <+: types := fun em w ex h =>
            List.IsPrefix.trans (by simp [Emit.freshTmp]) (List.IsPrefix.trans (writeLengthVarnode_prefix h) hpref)
          split at hu
          · -- 8 → 32
            have hp2 : (e1.freshTmp 32 (.op "Iop_8Uto32" [.tmp aTmp])).2.types <+: types :=
              List.IsPrefix.trans (writeLengthVarnode_prefix hu) hpref
            have hp1 : e1.types <+: types := hp_w e1 32 _ hu
            obtain ⟨va, ev1, hra_ok, haBits, _, hva_lt, _, hrel1, _, hlu1⟩ :=
              readLengthVarnode_sim hrel hra hp1
            have hva256 : va < 256 := hva_lt
            obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hrel1.run hp2 rfl (Nat.lt_trans hva_lt (by decide))
              (evalExpr_op1 (evalExpr_tmp hlu1) (by rw [evalOp_8Uto32, Nat.mod_eq_of_lt hva256]))
            have hrel2 := hrel1.extEnv hr2 he2 rfl rfl rfl rfl rfl rfl rfl
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeLengthVarnode_sim hrel2 hu hpref h2 (Nat.lt_trans hva_lt (by decide)) (fun hc => by cases hc)
            exact ⟨sc', g', ev', hw, by simp [hra_ok, Unary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          · -- 8 → 64
            have hp2 : (e1.freshTmp 64 (.op "Iop_8Uto64" [.tmp aTmp])).2.types <+: types :=
              List.IsPrefix.trans (writeLengthVarnode_prefix hu) hpref
            have hp1 : e1.types <+: types := hp_w e1 64 _ hu
            obtain ⟨va, ev1, hra_ok, haBits, _, hva_lt, _, hrel1, _, hlu1⟩ :=
              readLengthVarnode_sim hrel hra hp1
            have hva256 : va < 256 := hva_lt
            obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hrel1.run hp2 rfl (Nat.lt_trans hva_lt (by decide))
              (evalExpr_op1 (evalExpr_tmp hlu1) (by rw [evalOp_8Uto64, Nat.mod_eq_of_lt hva256]))
            have hrel2 := hrel1.extEnv hr2 he2 rfl rfl rfl rfl rfl rfl rfl
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeLengthVarnode_sim hrel2 hu hpref h2 (Nat.lt_trans hva_lt (by decide)) (fun hc => by cases hc)
            exact ⟨sc', g', ev', hw, by simp [hra_ok, Unary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          · -- 32 → 64
            have hp2 : (e1.freshTmp 64 (.op "Iop_32Uto64" [.tmp aTmp])).2.types <+: types :=
              List.IsPrefix.trans (writeLengthVarnode_prefix hu) hpref
            have hp1 : e1.types <+: types := hp_w e1 64 _ hu
            obtain ⟨va, ev1, hra_ok, haBits, _, hva_lt, _, hrel1, _, hlu1⟩ :=
              readLengthVarnode_sim hrel hra hp1
            obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hrel1.run hp2 rfl (Nat.lt_trans hva_lt (by decide))
              (evalExpr_op1 (evalExpr_tmp hlu1) (by rw [evalOp_32Uto64, Nat.mod_eq_of_lt hva_lt]))
            have hrel2 := hrel1.extEnv hr2 he2 rfl rfl rfl rfl rfl rfl rfl
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeLengthVarnode_sim hrel2 hu hpref h2 (Nat.lt_trans hva_lt (by decide)) (fun hc => by cases hc)
            exact ⟨sc', g', ev', hw, by simp [hra_ok, Unary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at hu
        | BOOL_NEGATE =>
          dsimp only at hu
          have hp2 : (e1.freshTmp 8 (.op "Iop_Xor8" [.tmp aTmp, .const 8 1])).2.types <+: types :=
            List.IsPrefix.trans (writeLengthVarnode_prefix hu) hpref
          have hp1 : e1.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp2
          obtain ⟨va, ev1, hra_ok, haBits, _, hva_lt, haB, hrel1, _, hlu1⟩ :=
            readLengthVarnode_sim hrel hra hp1
          simp only [Unary.widths, Bool.and_eq_true, beq_iff_eq] at hw
          have ha8 : aBits = 8 := by omega
          have hd8 : dstBits = 8 := by have := (bytesToBits_eq_mul hdb).1; omega
          subst ha8; subst hd8
          have hxor_lt : (va ^^^ 1) < Vex.bitMod 8 := Nat.xor_lt_two_pow hva_lt (by decide : 1 < 2 ^ 8)
          obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hrel1.run hp2 rfl hxor_lt
            (evalExpr_op2 (evalExpr_tmp hlu1) (evalExpr_const rfl (by decide)) (evalOp_xor8 _ _))
          have hrel2 := hrel1.extEnv hr2 he2 rfl rfl rfl rfl rfl rfl rfl
          have hxB : aBool = true → va ^^^ 1 < 2 := fun h => by
            have hlt2 := haB h
            have : va = 0 ∨ va = 1 := by omega
            rcases this with rfl | rfl <;> decide
          obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
            writeLengthVarnode_sim hrel2 hu hpref h2 hxor_lt hxB
          exact ⟨sc', g', ev', by simp [Unary.widths, hw.1, hw.2],
            by simp [hra_ok, Unary.eval, hwr_ok, Except.bind, bind], hrel'⟩
        | POPCOUNT =>
          dsimp only at hu
          cases hsw : e1.swarPopcount aBits aTmp with
          | error _ => simp [hsw] at hu
          | ok p =>
            rcases p with ⟨resTmp, e2⟩
            simp only [hsw] at hu
            have hp2 : e2.types <+: types := List.IsPrefix.trans (writeLengthVarnode_prefix hu) hpref
            have hp1 : e1.types <+: types := List.IsPrefix.trans (swarPopcount_prefix hsw) hp2
            obtain ⟨va, ev1, hra_ok, haBits, _, hva_lt, _, hrel1, _, hlu1⟩ :=
              readLengthVarnode_sim hrel hra hp1
            obtain ⟨ev2, hr2, he2, h2⟩ := swarPopcount_sim hrel1.run hsw hp2 hlu1 hva_lt
            obtain ⟨ha_le64, m1, m2, m3, m4, m5, m6, m7⟩ := swarPopcount_meta hsw
            have hrel2 := hrel1.extEnv hr2 he2 m1 m2 m3 m4 m5 m6 m7
            simp only [Unary.widths, beq_iff_eq] at hw
            have hd8 : dstBits = 8 := by have := (bytesToBits_eq_mul hdb).1; omega
            subst hd8
            have hcpop_lt : (BitVec.ofNat aBits va).cpop.toNat < Vex.bitMod 8 :=
              (hr2.envOk _ _ _ (lookupTemp_mem h2)).2.2.1
            rw [haBits] at h2 hcpop_lt
            obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
              writeLengthVarnode_sim hrel2 hu hpref h2 hcpop_lt (fun hc => by cases hc)
            exact ⟨sc', g', ev', by simp [Unary.widths, hw],
              by simp [hra_ok, Unary.eval, hwr_ok, Except.bind, bind], hrel'⟩
  · simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hu

private theorem emitShift_meta {e e' : Emit} {p : String} {aB aT bB bT out : Nat}
    (h : e.emitShift p aB aT bB bT = .ok (out, e')) :
    e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.emitShift at h
  cases hop : opForWidth p aB with
  | error _ => simp [hop, Except.bind, bind] at h
  | ok _ =>
    simp only [hop, Except.bind, bind] at h
    split at h <;> (try cases h) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem emitCmp_meta {e e' : Emit} {k : String} {b aT bT out : Nat}
    (h : e.emitCmp k b aT bT = .ok (out, e')) :
    e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.emitCmp at h
  split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem emitCarry_meta {e e' : Emit} {b aT bT out : Nat}
    (h : e.emitCarry b aT bT = .ok (out, e')) :
    e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.emitCarry at h
  cases hop : opForWidth "Iop_Add" b with
  | error _ => simp [hop, Except.bind, bind] at h
  | ok _ =>
    simp only [hop, Except.bind, bind] at h
    simpa [Emit.freshTmp] using emitCmp_meta h

private theorem emitSCarry_meta {e e' : Emit} {b aT bT out : Nat}
    (h : e.emitSCarry b aT bT = .ok (out, e')) :
    e'.tempMap = e.tempMap ∧ e'.flagsDirty = e.flagsDirty ∧
    e'.curCF = e.curCF ∧ e'.curPF = e.curPF ∧ e'.curZF = e.curZF ∧
    e'.curSF = e.curSF ∧ e'.curOF = e.curOF := by
  unfold Emit.emitSCarry at h
  cases hop : opForWidth "Iop_Add" b with
  | error _ => simp [hop, Except.bind, bind] at h
  | ok _ =>
    rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      simp only [opForWidth, pure, Except.pure, Except.bind, bind, Except.ok.injEq] at h
      cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem emitLengthBinary_sim {types : List Nat} {sc : Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 : State}
    {op : Binary} {dst a b : Varnode}
    (hrel : LengthEmitRel types sc e g0 g env s0)
    (hb : emitLengthBinary e op dst a b = .ok e')
    (hpref : e'.types <+: types) :
    ∃ sc' g' env',
      op.widths dst.size a.size b.size = true ∧
      (do
        let v := op.eval a.size (← sc.read a) (← sc.read b)
        sc.write dst v) = .ok sc' ∧
      LengthEmitRel types sc' e' g0 g' env' s0 := by
  unfold emitLengthBinary at hb
  by_cases hw : op.widths dst.size a.size b.size = true
  · simp only [hw, ↓reduceIte, Except.bind, bind, pure, Except.pure] at hb
    cases hdb : bytesToBits dst.size with
    | error _ => simp [hdb] at hb
    | ok dstBits =>
      simp only [hdb] at hb
      cases hra : readLengthVarnode e a with
      | error _ => simp [hra] at hb
      | ok ra =>
        rcases ra with ⟨aBits, aTmp, aBool, e1⟩
        simp only [hra] at hb
        cases hrb : readLengthVarnode e1 b with
        | error _ => simp [hrb] at hb
        | ok rb =>
          rcases rb with ⟨bBits, bTmp, bBool, e2⟩
          simp only [hrb] at hb
          have hreadBoth : e2.types <+: types →
              ∃ va vb ev2, sc.read a = .ok va ∧ sc.read b = .ok vb ∧
                aBits = 8 * a.size ∧ bBits = 8 * b.size ∧
                Vex.validWidth aBits = true ∧
                va < Vex.bitMod aBits ∧ vb < Vex.bitMod bBits ∧
                (aBool = true → va < 2) ∧ (bBool = true → vb < 2) ∧
                LengthEmitRel types sc e2 g0 g ev2 s0 ∧
                Vex.lookupTemp ev2 aTmp = .ok (aBits, va) ∧
                Vex.lookupTemp ev2 bTmp = .ok (bBits, vb) := by
            intro hp2
            have hp1 : e1.types <+: types := List.IsPrefix.trans (readLengthVarnode_prefix hrb) hp2
            obtain ⟨va, ev1, hra_ok, haB, haV, hva_lt, haBool, hrel1, _, hlu1⟩ :=
              readLengthVarnode_sim hrel hra hp1
            obtain ⟨vb, ev2, hrb_ok, hbB, _, hvb_lt, hbBool, hrel2, he2, hlu2⟩ :=
              readLengthVarnode_sim hrel1 hrb hp2
            exact ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, haV, hva_lt, hvb_lt, haBool, hbBool,
              hrel2, he2.preserve hrel1.run hlu1, hlu2⟩
          cases op with
          | INT_ADD =>
            dsimp only at hb
            cases hop : opForWidth "Iop_Add" aBits with
            | error _ => simp [hop] at hb
            | ok nm =>
              simp only [hop] at hb
              have hp3 : (e2.freshTmp aBits (.op nm [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
                List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, haV, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hda : dstBits = aBits := by have := (bytesToBits_eq_mul hdb).1; omega
              rw [hab] at hluB hvb_lt; subst dstBits
              have hop_ev : Vex.evalOp nm [(aBits, va), (aBits, vb)] = .ok (aBits, (va + vb) % Vex.bitMod aBits) := by
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact evalOp_add8 va vb
                · exact evalOp_add32 va vb
                · exact evalOp_add64 va vb
              obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hrel2.run hp3 haV (Nat.mod_lt _ (Nat.two_pow_pos aBits))
                (evalExpr_op2 (evalExpr_tmp hluA) (evalExpr_tmp hluB) hop_ev)
              have hrel3 := hrel2.extEnv hr3 he3 rfl rfl rfl rfl rfl rfl rfl
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 (Nat.mod_lt _ (Nat.two_pow_pos aBits)) (fun hc => by cases hc)
              have hmod : Vex.bitMod aBits = modulus a.size := by simp [Vex.bitMod, modulus, haB]
              rw [hmod] at hwr_ok
              exact ⟨sc', g', ev', by simp [Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_SUB =>
            dsimp only at hb
            cases hop : opForWidth "Iop_Sub" aBits with
            | error _ => simp [hop] at hb
            | ok nm =>
              simp only [hop] at hb
              have hp3 : (e2.freshTmp aBits (.op nm [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
                List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, haV, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hda : dstBits = aBits := by have := (bytesToBits_eq_mul hdb).1; omega
              rw [hab] at hluB hvb_lt; subst dstBits
              have hop_ev : Vex.evalOp nm [(aBits, va), (aBits, vb)] = .ok (aBits, (va + Vex.bitMod aBits - vb) % Vex.bitMod aBits) := by
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact evalOp_sub8 va vb
                · exact evalOp_sub32 va vb
                · exact evalOp_sub64 va vb
              obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hrel2.run hp3 haV (Nat.mod_lt _ (Nat.two_pow_pos aBits))
                (evalExpr_op2 (evalExpr_tmp hluA) (evalExpr_tmp hluB) hop_ev)
              have hrel3 := hrel2.extEnv hr3 he3 rfl rfl rfl rfl rfl rfl rfl
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 (Nat.mod_lt _ (Nat.two_pow_pos aBits)) (fun hc => by cases hc)
              have hmod : Vex.bitMod aBits = modulus a.size := by simp [Vex.bitMod, modulus, haB]
              rw [hmod] at hwr_ok
              exact ⟨sc', g', ev', by simp [Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_MULT =>
            dsimp only at hb
            cases hop : opForWidth "Iop_Mul" aBits with
            | error _ => simp [hop] at hb
            | ok nm =>
              simp only [hop] at hb
              have hp3 : (e2.freshTmp aBits (.op nm [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
                List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, haV, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hda : dstBits = aBits := by have := (bytesToBits_eq_mul hdb).1; omega
              rw [hab] at hluB hvb_lt; subst dstBits
              have hop_ev : Vex.evalOp nm [(aBits, va), (aBits, vb)] = .ok (aBits, (va * vb) % Vex.bitMod aBits) := by
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact rfl
                · exact rfl
                · exact evalOp_mul64 va vb
              obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hrel2.run hp3 haV (Nat.mod_lt _ (Nat.two_pow_pos aBits))
                (evalExpr_op2 (evalExpr_tmp hluA) (evalExpr_tmp hluB) hop_ev)
              have hrel3 := hrel2.extEnv hr3 he3 rfl rfl rfl rfl rfl rfl rfl
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 (Nat.mod_lt _ (Nat.two_pow_pos aBits)) (fun hc => by cases hc)
              have hmod : Vex.bitMod aBits = modulus a.size := by simp [Vex.bitMod, modulus, haB]
              rw [hmod] at hwr_ok
              exact ⟨sc', g', ev', by simp [Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_AND =>
            dsimp only at hb
            cases hop : opForWidth "Iop_And" aBits with
            | error _ => simp [hop] at hb
            | ok nm =>
              simp only [hop] at hb
              have hp3 : (e2.freshTmp aBits (.op nm [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
                List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, haV, hva_lt, hvb_lt, haBool, hbBool, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hda : dstBits = aBits := by have := (bytesToBits_eq_mul hdb).1; omega
              rw [hab] at hluB hvb_lt; subst dstBits
              have hop_ev : Vex.evalOp nm [(aBits, va), (aBits, vb)] = .ok (aBits, va &&& vb) := by
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact evalOp_and8 va vb
                · exact evalOp_and32 va vb
                · exact evalOp_and64 va vb
              have hand_lt : (va &&& vb) < Vex.bitMod aBits := Nat.and_lt_two_pow va hvb_lt
              obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hrel2.run hp3 haV hand_lt
                (evalExpr_op2 (evalExpr_tmp hluA) (evalExpr_tmp hluB) hop_ev)
              have hrel3 := hrel2.extEnv hr3 he3 rfl rfl rfl rfl rfl rfl rfl
              have hbool_and : (aBits == 8 && (aBool || bBool)) = true → va &&& vb < 2 := by
                intro h
                simp only [Bool.and_eq_true, Bool.or_eq_true] at h
                rcases h.2 with ha1 | hb1
                · exact Nat.lt_of_le_of_lt (Nat.and_le_left) (haBool ha1)
                · exact Nat.lt_of_le_of_lt (Nat.and_le_right) (hbBool hb1)
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 hand_lt hbool_and
              exact ⟨sc', g', ev', by simp [Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_OR =>
            dsimp only at hb
            cases hop : opForWidth "Iop_Or" aBits with
            | error _ => simp [hop] at hb
            | ok nm =>
              simp only [hop] at hb
              have hp3 : (e2.freshTmp aBits (.op nm [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
                List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (by simp [Emit.freshTmp]) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, haV, hva_lt, hvb_lt, haBool, hbBool, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hda : dstBits = aBits := by have := (bytesToBits_eq_mul hdb).1; omega
              rw [hab] at hluB hvb_lt; subst dstBits
              have hop_ev : Vex.evalOp nm [(aBits, va), (aBits, vb)] = .ok (aBits, va ||| vb) := by
                rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact evalOp_or8 va vb
                · exact evalOp_or32 va vb
                · exact evalOp_or64 va vb
              have hor_lt : (va ||| vb) < Vex.bitMod aBits := Nat.or_lt_two_pow hva_lt hvb_lt
              obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hrel2.run hp3 haV hor_lt
                (evalExpr_op2 (evalExpr_tmp hluA) (evalExpr_tmp hluB) hop_ev)
              have hrel3 := hrel2.extEnv hr3 he3 rfl rfl rfl rfl rfl rfl rfl
              have hbool_or : (aBits == 8 && aBool && bBool) = true → va ||| vb < 2 := by
                intro h
                simp only [Bool.and_eq_true] at h
                exact Nat.or_lt_two_pow (n := 1) (haBool h.1.2) (hbBool h.2)
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 hor_lt hbool_or
              exact ⟨sc', g', ev', by simp [Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_RIGHT =>
            dsimp only at hb
            cases hsh : e2.emitShift "Iop_Shr" aBits aTmp bBits bTmp with
            | error _ => simp [hsh] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩
              simp only [hsh] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitShift_prefix hsh) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, haV, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              obtain ⟨ev3, hr3, he3, h3⟩ :=
                emitShift_sim hrel2.run hsh hp3 (Or.inl rfl) hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitShift_meta hsh
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              simp only [Binary.widths, beq_iff_eq] at hw
              have hda : dstBits = aBits := by have := (bytesToBits_eq_mul hdb).1; omega
              subst dstBits
              simp only [beq_self_eq_true, ↓reduceIte] at h3
              have hres_lt : (if vb < aBits then va / 2 ^ vb else 0) < Vex.bitMod aBits := by
                by_cases hlt : vb < aBits
                · simp only [hlt, ↓reduceIte]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva_lt
                · simp only [hlt, ↓reduceIte, Vex.bitMod]; exact Nat.two_pow_pos aBits
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 hres_lt (fun hc => by cases hc)
              rw [haB] at hwr_ok
              exact ⟨sc', g', ev', by simp [Binary.widths, hw],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_EQUAL =>
            dsimp only at hb
            cases hcm : e2.emitCmp "EQ" aBits aTmp bTmp with
            | error _ => simp [hcm] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩
              simp only [hcm] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitCmp_prefix hcm) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hd8 : dstBits = 8 := by have := (bytesToBits_eq_mul hdb).1; omega
              rw [hab] at hluB hvb_lt; subst dstBits
              obtain ⟨ev3, res, hr3, he3, h3, hres2, heq, _, _, _⟩ :=
                emitCmp_sim hrel2.run hcm hp3 hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitCmp_meta hcm
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 (Nat.lt_trans hres2 (by decide)) (fun _ => hres2)
              rw [heq rfl] at hwr_ok
              exact ⟨sc', g', ev', by simp [Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_NOTEQUAL =>
            dsimp only at hb
            cases hcm : e2.emitCmp "NE" aBits aTmp bTmp with
            | error _ => simp [hcm] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩
              simp only [hcm] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitCmp_prefix hcm) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hd8 : dstBits = 8 := by have := (bytesToBits_eq_mul hdb).1; omega
              rw [hab] at hluB hvb_lt; subst dstBits
              obtain ⟨ev3, res, hr3, he3, h3, hres2, _, hne, _, _⟩ :=
                emitCmp_sim hrel2.run hcm hp3 hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitCmp_meta hcm
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 (Nat.lt_trans hres2 (by decide)) (fun _ => hres2)
              rw [hne rfl] at hwr_ok
              exact ⟨sc', g', ev', by simp [Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_SLESS =>
            dsimp only at hb
            cases hcm : e2.emitCmp "LTS" aBits aTmp bTmp with
            | error _ => simp [hcm] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩
              simp only [hcm] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitCmp_prefix hcm) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hd8 : dstBits = 8 := by have := (bytesToBits_eq_mul hdb).1; omega
              rw [hab] at hluB hvb_lt; subst dstBits
              obtain ⟨ev3, res, hr3, he3, h3, hres2, _, _, _, hlts⟩ :=
                emitCmp_sim hrel2.run hcm hp3 hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitCmp_meta hcm
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 (Nat.lt_trans hres2 (by decide)) (fun _ => hres2)
              rw [hlts rfl, haB] at hwr_ok
              exact ⟨sc', g', ev', by simp [Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_CARRY =>
            dsimp only at hb
            cases hca : e2.emitCarry aBits aTmp bTmp with
            | error _ => simp [hca] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩
              simp only [hca] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitCarry_prefix hca) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hd8 : dstBits = 8 := by have := (bytesToBits_eq_mul hdb).1; omega
              rw [hab] at hluB hvb_lt; subst dstBits
              obtain ⟨ev3, hr3, he3, h3⟩ :=
                emitCarry_sim hrel2.run hca hp3 hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitCarry_meta hca
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              have hres2 : (if Vex.bitMod aBits ≤ va + vb then 1 else 0) < 2 := by
                by_cases h : Vex.bitMod aBits ≤ va + vb <;> simp [h]
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 (Nat.lt_trans hres2 (by decide)) (fun _ => hres2)
              have hmod : Vex.bitMod aBits = modulus a.size := by simp [Vex.bitMod, modulus, haB]
              rw [hmod] at hwr_ok
              exact ⟨sc', g', ev', by simp [Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
          | INT_SCARRY =>
            dsimp only at hb
            cases hsc : e2.emitSCarry aBits aTmp bTmp with
            | error _ => simp [hsc] at hb
            | ok p =>
              rcases p with ⟨resTmp, e3⟩
              simp only [hsc] at hb
              have hp3 : e3.types <+: types := List.IsPrefix.trans (writeLengthVarnode_prefix hb) hpref
              have hp2 : e2.types <+: types := List.IsPrefix.trans (emitSCarry_prefix hsc) hp3
              obtain ⟨va, vb, ev2, hra_ok, hrb_ok, haB, hbB, _, hva_lt, hvb_lt, _, _, hrel2, hluA, hluB⟩ :=
                hreadBoth hp2
              simp only [Binary.widths, Bool.and_eq_true, beq_iff_eq] at hw
              have hab : bBits = aBits := by omega
              have hd8 : dstBits = 8 := by have := (bytesToBits_eq_mul hdb).1; omega
              rw [hab] at hluB hvb_lt; subst dstBits
              obtain ⟨ev3, hr3, he3, h3⟩ :=
                emitSCarry_sim hrel2.run hsc hp3 hluA hluB hva_lt hvb_lt
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := emitSCarry_meta hsc
              have hrel3 := hrel2.extEnv hr3 he3 m1 m2 m3 m4 m5 m6 m7
              have hres2 : (if (BitVec.ofNat aBits va).saddOverflow (BitVec.ofNat aBits vb) then 1 else 0) < 2 := by
                cases (BitVec.ofNat aBits va).saddOverflow (BitVec.ofNat aBits vb) <;> decide
              obtain ⟨sc', g', ev', hwr_ok, hrel'⟩ :=
                writeLengthVarnode_sim hrel3 hb hpref h3 (Nat.lt_trans hres2 (by decide)) (fun _ => hres2)
              rw [haB] at hwr_ok
              exact ⟨sc', g', ev', by simp [Binary.widths, hw.1, hw.2],
                by simp [hra_ok, hrb_ok, Binary.eval, hwr_ok, Except.bind, bind], hrel'⟩
  · simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hb

private theorem find?_mapM_ok {α β : Type} {f : α → Except BridgeError β}
    {p : α → Bool} {q : β → Bool} {xs : List α} {ys : List β}
    (hmap : xs.mapM f = .ok ys)
    (hpred : ∀ a b, f a = .ok b → q b = p a) :
    (match xs.find? p, ys.find? q with
    | none, none => True
    | some a, some b => f a = .ok b
    | _, _ => False) := by
  induction xs generalizing ys with
  | nil =>
    cases hmap; trivial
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
        · exact hf

theorem emitLengthOps_sim {types : List Nat} {ft : Nat} {ops : List Op} {sc : Scratch} {e e' : Emit}
    {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 : State}
    (hrel : LengthEmitRel types sc e g0 g env s0)
    (hemit : emitLengthOps ft ops e = .ok e')
    (hpref : e'.types <+: types) :
    ∃ pc' r' g',
      executeOps ft ops sc = .ok (.next pc' r') ∧
      LengthGuestRel r' g' ∧
      ((pc' = ft ∧ ∃ env',
          Vex.execStmts .regOnly {} types e'.stmts g0 [] s0 = .ok (.inl (g', env', s0)) ∧
          (∀ id w v, (id, w, v) ∈ env' → id < e'.types.length)) ∨
       (pc' ∈ lengthOpTargets ops ∧
        Vex.execStmts .regOnly {} types e'.stmts g0 [] s0 = .ok (.inr (.next pc' g' s0)))) := by
  induction ops generalizing sc e g env with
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
      simpa [fl, boolNat_beq1 hrel.cf_lt, boolNat_beq1 hrel.pf_lt, boolNat_beq1 hrel.zf_lt,
        boolNat_beq1 hrel.sf_lt, boolNat_beq1 hrel.of_lt] using ⟨c1, c2, c3, c4, c5⟩
    obtain ⟨g', ev', hr', _, hrax, _, _, _, _, hrdi, _, _, hcc', hfl', _⟩ :=
      flushFlags_sim hrel.run hpref hrel.ccBounds hrel.flagsClean hdirty_bn
    exact ⟨ft, sc.regs, g', rfl,
      ⟨hrdi.trans hrel.rdi_eq, hrax.trans hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
        hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hcc', hfl'⟩,
      Or.inl ⟨rfl, ev', hr'.execOk, fun id w v hm => (hr'.envOk id w v hm).1⟩⟩
  | cons op rest ih =>
    cases op with
    | unary uop dst a =>
      unfold emitLengthOps at hemit
      cases hu : emitLengthUnary e uop dst a with
      | error _ => simp [hu, Except.bind, bind] at hemit
      | ok e1 =>
        simp only [hu, Except.bind, bind] at hemit
        have hp1 : e1.types <+: types := List.IsPrefix.trans (emitLengthOps_prefix hemit) hpref
        obtain ⟨sc1, g1, ev1, hw, hstep, hrel1⟩ := emitLengthUnary_sim hrel hu hp1
        obtain ⟨pc', r', g', hexec, hgr, hvex⟩ := ih hrel1 hemit
        refine ⟨pc', r', g', ?_, hgr, hvex⟩
        unfold executeOps
        simp only [hw, ↓reduceIte]
        cases hsr : sc.read a with
        | error _ => simp [hsr, Except.bind, bind] at hstep
        | ok va =>
          simp only [hsr, Except.bind, bind] at hstep ⊢
          rw [hstep]
          exact hexec
    | binary bop dst a b =>
      unfold emitLengthOps at hemit
      cases hb : emitLengthBinary e bop dst a b with
      | error _ => simp [hb, Except.bind, bind] at hemit
      | ok e1 =>
        simp only [hb, Except.bind, bind] at hemit
        have hp1 : e1.types <+: types := List.IsPrefix.trans (emitLengthOps_prefix hemit) hpref
        obtain ⟨sc1, g1, ev1, hw, hstep, hrel1⟩ := emitLengthBinary_sim hrel hb hp1
        obtain ⟨pc', r', g', hexec, hgr, hvex⟩ := ih hrel1 hemit
        refine ⟨pc', r', g', ?_, hgr, hvex⟩
        unfold executeOps
        simp only [hw, ↓reduceIte]
        cases hra : sc.read a with
        | error _ => simp [hra, Except.bind, bind] at hstep
        | ok va =>
          simp only [hra, Except.bind, bind] at hstep ⊢
          cases hrb : sc.read b with
          | error _ => simp [hrb] at hstep
          | ok vb =>
            simp only [hrb] at hstep ⊢
            rw [hstep]
            exact hexec
    | CBRANCH target cond =>
      cases rest with
      | cons _ _ => cases hemit
      | nil =>
        simp only [emitLengthOps] at hemit
        by_cases hcsz : (cond.size == 1) = true
        · have hcsz1 : cond.size = 1 := by simpa using hcsz
          simp only [hcsz, ↓reduceIte, Except.bind, bind, pure, Except.pure] at hemit
          by_cases htlt : target < Vex.bitMod 64
          · simp only [htlt, ↓reduceIte] at hemit
            cases hr : readLengthVarnode e cond with
            | error _ => simp [hr] at hemit
            | ok rc =>
              rcases rc with ⟨cBits, cTmp, _, e1⟩
              simp only [hr, Except.ok.injEq] at hemit
              subst hemit
              let e2 := e1.flushFlags
              let s3 := e2.freshTmp 1 (.op "Iop_CmpNE8" [.tmp cTmp, .const 8 0])
              have hp3 : s3.2.types <+: types := hpref
              have hp2 : e2.types <+: types :=
                List.IsPrefix.trans (by simp [e2, Emit.freshTmp, Emit.addStmt]) hpref
              have hp1 : e1.types <+: types :=
                List.IsPrefix.trans (flushFlags_prefix e1) hp2
              obtain ⟨vc, ev1, hrd_ok, hcBits, _, _, _, hrel1, _, hlu1⟩ :=
                readLengthVarnode_sim hrel hr hp1
              have hc8 : cBits = 8 := by omega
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
                simpa [fl, boolNat_beq1 hrel1.cf_lt, boolNat_beq1 hrel1.pf_lt, boolNat_beq1 hrel1.zf_lt,
                  boolNat_beq1 hrel1.sf_lt, boolNat_beq1 hrel1.of_lt] using ⟨c1, c2, c3, c4, c5⟩
              obtain ⟨g', ev2, hr2, he2, hrax, _, _, _, _, hrdi, _, _, hcc', hfl', _⟩ :=
                flushFlags_sim hrel1.run hp2 hrel1.ccBounds hrel1.flagsClean hdirty_bn
              have hlu2 := he2.preserve hrel1.run hlu1
              obtain ⟨ev3, hr3, _, h3⟩ := freshTmp_step hr2 hp3 rfl (boolNat_lt2 (vc != 0))
                (evalExpr_op2 (evalExpr_tmp hlu2) (evalExpr_const rfl (by decide)) (evalOp_cmpNE8 vc 0))
              have hgr : LengthGuestRel sc.regs g' :=
                ⟨hrdi.trans hrel1.rdi_eq, hrax.trans hrel1.rax_eq, hrel1.rdi_lt, hrel1.rax_lt,
                  hrel1.cf_lt, hrel1.of_lt, hrel1.sf_lt, hrel1.pf_lt, hrel1.zf_lt, hcc', hfl'⟩
              have hexec_ghidra : executeOps ft [.CBRANCH target cond] sc =
                  .ok (.next (if vc = 0 then ft else target) sc.regs) := by
                simp [executeOps, hcsz1, hrd_ok, Except.bind, bind, pure, Except.pure]
              by_cases hvc0 : vc = 0
              · refine ⟨ft, sc.regs, g', by simpa [hvc0] using hexec_ghidra, hgr,
                  Or.inl ⟨rfl, ev3, ?_, fun id w v hm => (hr3.envOk id w v hm).1⟩⟩
                change Vex.execStmts .regOnly {} _ (s3.2.stmts ++ [.exit (.tmp s3.1) target "Ijk_Boring" 184]) g0 [] s0 = _
                rw [execStmts_append hr3.noExit hr3.execOk]
                have hzero : Vex.evalExpr .regOnly {} g' ev3 s0 (.tmp s3.1) = .ok (1, 0, s0) := by
                  have := evalExpr_tmp (mode := .regOnly) (l := {}) (g := g') (s := s0) h3
                  simpa [hvc0, boolNat] using this
                rw [execStmts_exit htlt hzero]
                rfl
              · refine ⟨target, sc.regs, { g' with rip := target }, by simpa [hvc0] using hexec_ghidra,
                  hgr.withRip target, Or.inr ⟨by simp [lengthOpTargets], ?_⟩⟩
                change Vex.execStmts .regOnly {} _ (s3.2.stmts ++ [.exit (.tmp s3.1) target "Ijk_Boring" 184]) g0 [] s0 = _
                rw [execStmts_append hr3.noExit hr3.execOk]
                have hone : Vex.evalExpr .regOnly {} g' ev3 s0 (.tmp s3.1) = .ok (1, 1, s0) := by
                  have hne0 : (vc != 0) = true := by simp [bne, hvc0]
                  have := evalExpr_tmp (mode := .regOnly) (l := {}) (g := g') (s := s0) h3
                  simpa [hne0, boolNat] using this
                rw [execStmts_exit htlt hone]
                rfl
          · simp [htlt, throw, throwThe, MonadExceptOf.throw] at hemit
        · simp [hcsz, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hemit
    | LOAD_RAM _ _ | RETURN _ => cases hemit

theorem ghidraLengthInstrToVex_addr {i : Instr} {b : Vex.Raw.Block}
    (h : ghidraLengthInstrToVex i = .ok b) : b.address = i.pc := by
  unfold ghidraLengthInstrToVex at h
  by_cases hsz : (i.size == 0 || i.size > 15) = true
  · simp [hsz, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte, Except.bind, bind, pure, Except.pure] at h
    by_cases hft : i.pc + i.size ≥ Vex.bitMod 64
    · simp [hft, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [hft, ↓reduceIte] at h
      split at h
      · simp only [Except.ok.injEq] at h; subst h; rfl
      · cases he : emitLengthOps (i.pc + i.size) i.ops { stmts := [.mark i.pc i.size 0] } with
        | error _ => simp [he] at h
        | ok e => simp only [he, Except.ok.injEq] at h; subst h; rfl

theorem ghidraLengthInstrToVex_sim {i : Instr} {b : Vex.Raw.Block}
    {r : Regs} {g : Vex.Guest} {s0 : State}
    (h : ghidraLengthInstrToVex i = .ok b)
    (hrel : LengthGuestRel r g) :
    ∃ flow vflow,
      i.step r = .ok flow ∧
      Vex.execBlock .regOnly {} b g s0 = .ok vflow ∧
      (match flow, vflow with
      | .done r', .done g' s' => LengthGuestRel r' g' ∧ s' = s0
      | .next pc' r', .next vpc' g' s' => vpc' = pc' ∧ LengthGuestRel r' g' ∧ s' = s0
      | _, _ => False) := by
  unfold ghidraLengthInstrToVex at h
  by_cases hsz : (i.size == 0 || i.size > 15) = true
  · simp [hsz, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
  · have hszPos : 0 < i.size := by
      have h0 : ¬(i.size == 0) = true := fun h0 => hsz (by simp [h0])
      have h0' : i.size ≠ 0 := by simpa using h0
      omega
    have hszLe15 : i.size ≤ 15 := by
      have h1 : ¬(decide (i.size > 15) = true) := fun h1 => hsz (by simp [h1])
      have h1' : ¬(i.size > 15) := by simpa using h1
      omega
    simp only [hsz, Bool.false_eq_true, ↓reduceIte, Except.bind, bind, pure, Except.pure] at h
    by_cases hft : i.pc + i.size ≥ Vex.bitMod 64
    · simp [hft, throw, throwThe, MonadExceptOf.throw] at h
    · have hftLt : i.pc + i.size < Vex.bitMod 64 := by omega
      simp only [hft, ↓reduceIte] at h
      split at h
      · rename_i hretOps
        simp only [Except.ok.injEq] at h
        subst h
        refine ⟨.done r, .done g s0, by simp [Instr.step, hretOps],
          emitRetBlock_exec ⟨hszPos, hszLe15⟩, hrel, rfl⟩
      · rename_i hnotRet
        cases he : emitLengthOps (i.pc + i.size) i.ops { stmts := [.mark i.pc i.size 0] } with
        | error _ => simp [he] at h
        | ok e' =>
          simp only [he, Except.ok.injEq] at h
          subst h
          have hrun0 : EmitRun .regOnly {} e'.types { stmts := [.mark i.pc i.size 0] } g g [] s0 s0 :=
            ⟨by simp,
              by simp [isExitStmt],
              by rw [execStmts_mark ⟨hszPos, hszLe15⟩ hftLt]; rfl,
              fun _ _ _ hm => by cases hm⟩
          have hrel0 : LengthEmitRel e'.types ⟨r, []⟩ { stmts := [.mark i.pc i.size 0] } g g [] s0 :=
            ⟨hrun0, hrel.rdi_eq, hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
              hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
              hrel.ccBounds, (fun _ => hrel.flags_ok), (fun hc => by cases hc), fun _ => trivial⟩
          obtain ⟨pc', r', g', hexecOps, hgr, hvex⟩ := emitLengthOps_sim hrel0 he (List.prefix_refl _)
          have hstep : i.step r = .ok (.next pc' r') := by
            unfold Instr.step
            split
            · rename_i hmatch; exact absurd hmatch hnotRet
            · exact hexecOps
          rcases hvex with ⟨rfl, env', hstmts, _⟩ | ⟨_, hstmts⟩
          · refine ⟨.next (i.pc + i.size) r', .next (i.pc + i.size) { g' with rip := i.pc + i.size } s0,
              hstep, ?_, rfl, hgr.withRip _, rfl⟩
            simp [Vex.execBlock, hftLt, hstmts, Except.bind, bind]
          · refine ⟨.next pc' r', .next pc' g' s0, hstep, ?_, rfl, hgr, rfl⟩
            simp [Vex.execBlock, hftLt, hstmts, Except.bind, bind]

/-- Complete multi-step simulation of `ghidraLengthToVex` for arbitrary programs, inputs, and fuel. -/
theorem ghidraLengthToVex_execute_sim {prog : List Instr} {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthToVex prog = .ok blocks)
    (fuel pc : Nat) {r : Regs} {g : Vex.Guest} (hrel : LengthGuestRel r g) (s0 : State) :
    match execute prog fuel pc r, Vex.execute .regOnly blocks {} fuel pc g s0 with
    | .ok r', .ok (g', s') => LengthGuestRel r' g' ∧ s' = s0
    | .error .exhausted, .error .exhausted => True
    | .error .badPC, .error (.badPC _) => True
    | _, _ => False := by
  have hmap : prog.mapM ghidraLengthInstrToVex = .ok blocks := by
    unfold ghidraLengthToVex at htr
    by_cases hemp : prog.isEmpty = true
    · simp [hemp, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at htr
    · simp only [hemp, Except.bind, bind] at htr
      cases hd : checkDistinctNat (prog.map (·.pc)) with
      | error _ => simp [hd] at htr
      | ok _ =>
        simp only [hd] at htr
        cases ho : checkNonOverlappingSpans (prog.map fun i => (i.pc, i.size)) with
        | error _ => simp [ho] at htr
        | ok _ => simpa [ho] using htr
  induction fuel generalizing pc r g with
  | zero => trivial
  | succ n ih =>
    unfold execute Vex.execute
    have hfind := find?_mapM_ok (p := fun i : Instr => i.pc == pc)
      (q := fun b : Vex.Raw.Block => b.address == pc) hmap
      (fun i b hi => by rw [ghidraLengthInstrToVex_addr hi])
    cases hfp : prog.find? (·.pc == pc) with
    | none =>
      cases hfb : blocks.find? (·.address == pc) with
      | none => simp [throw, throwThe, MonadExceptOf.throw]
      | some _ => simp [hfp, hfb] at hfind
    | some i =>
      cases hfb : blocks.find? (·.address == pc) with
      | none => simp [hfp, hfb] at hfind
      | some b =>
        simp only [hfp, hfb] at hfind ⊢
        obtain ⟨flow, vflow, hstep, hvstep, hmatch⟩ := ghidraLengthInstrToVex_sim (s0 := s0) hfind hrel
        simp only [hstep, hvstep, Except.bind, bind, pure, Except.pure]
        cases flow with
        | next pc' r' =>
          cases vflow with
          | next vpc' g' s' =>
            obtain ⟨rfl, hgr, rfl⟩ := hmatch
            exact ih _ hgr
          | done _ _ => exact False.elim hmatch
        | done r' =>
          cases vflow with
          | next _ _ _ => exact False.elim hmatch
          | done g' s' => exact hmatch

/-- Direct preservation: if Ghidra `execute prog fuel 0 { rdi := x.toNat } = .ok r'`, then
`Vex.runLength blocks fuel x caller = .ok ((r'.rax % modulus 4).toUInt64, caller)`. -/
theorem ghidraLengthToVex_preserves_ok {σ : Type} {prog : List Instr} {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthToVex prog = .ok blocks)
    {fuel : Nat} {x : UInt64} {r' : Regs} (caller : σ)
    (hok : execute prog fuel 0 { rdi := x.toNat } = .ok r') :
    Vex.runLength blocks fuel x caller = .ok ((r'.rax % modulus 4).toUInt64, caller) := by
  have hsim := ghidraLengthToVex_execute_sim htr fuel 0 (lengthGuestRel_init x) {}
  rw [hok] at hsim
  unfold Vex.runLength
  cases hvx : Vex.execute .regOnly blocks {} fuel 0 { rdi := x.toNat } {} with
  | error _ => rw [hvx] at hsim; exact False.elim hsim
  | ok p =>
    rcases p with ⟨g', s'⟩
    rw [hvx] at hsim
    obtain ⟨hgr, _⟩ := hsim
    simp [hgr.rax_eq, modulus, Vex.bitMod, Except.bind, bind, pure, Except.pure]

/-- Reflection: if `Vex.runLength blocks fuel x caller = .ok (n, caller')`, then `caller' = caller`
and Ghidra `execute` also succeeds with the exact same return value `n`. -/
theorem ghidraLengthToVex_reflects_ok {σ : Type} {prog : List Instr} {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthToVex prog = .ok blocks)
    {fuel : Nat} {x n : UInt64} {caller caller' : σ}
    (hok : Vex.runLength blocks fuel x caller = .ok (n, caller')) :
    caller' = caller ∧
    ∃ r', execute prog fuel 0 { rdi := x.toNat } = .ok r' ∧
      n = (r'.rax % modulus 4).toUInt64 := by
  have hsim := ghidraLengthToVex_execute_sim htr fuel 0 (lengthGuestRel_init x) {}
  unfold Vex.runLength at hok
  cases hvx : Vex.execute .regOnly blocks {} fuel 0 { rdi := x.toNat } {} with
  | error _ => simp [hvx, Except.bind, bind] at hok
  | ok p =>
    rcases p with ⟨g', s'⟩
    simp only [hvx, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨hn, hcal⟩ := hok
    rw [hvx] at hsim
    cases hgh : execute prog fuel 0 { rdi := x.toNat } with
    | error _ => rw [hgh] at hsim; simp at hsim
    | ok r' =>
      rw [hgh] at hsim
      obtain ⟨hgr, _⟩ := hsim
      exact ⟨hcal.symm, r', rfl, by rw [← hn, hgr.rax_eq]; rfl⟩

/-- Concrete instance: `ghidraLengthToVex` succeeds on the real Ghidra `sqlite3VarintLen` fixture `code`,
and preserves its exact semantics over all `UInt64` and all `fuel ≥ budget`. -/
theorem ghidraLengthFixture_translated :
    ∃ blocks, ghidraLengthToVex code = .ok blocks ∧ blocks.length = 10 := by
  have h : (match ghidraLengthToVex code with | .ok bs => bs.length == 10 | .error _ => false) = true := by
    decide
  cases htr : ghidraLengthToVex code with
  | error _ => rw [htr] at h; cases h
  | ok bs => rw [htr] at h; exact ⟨bs, rfl, by simpa using h⟩

private theorem groups_le_succ : ∀ k v, groups k v ≤ k + 1
  | 0, _ => by simp [groups]
  | k + 1, v => by
    unfold groups
    split
    · omega
    · have ih := groups_le_succ k (v / 128); omega

theorem ghidraLengthFixture_run_eq {σ : Type} {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthToVex code = .ok blocks) (x : UInt64) (caller : σ)
    {fuel : Nat} (hf : budget ≤ fuel) :
    Vex.runLength blocks fuel x caller = .ok (measured x, caller) := by
  obtain ⟨r', hok, _, hrax⟩ := finished { rdi := x.toNat } x.toBitVec.isLt fuel hf
  rw [ghidraLengthToVex_preserves_ok htr caller hok, hrax]
  have hlt : groups 10 x.toNat < modulus 4 :=
    Nat.lt_of_le_of_lt (groups_le_succ 10 x.toNat) (by decide)
  rw [Nat.mod_eq_of_lt hlt]
  rfl

/-! ## General simulation for block-level `ghidraLengthPacketToVex` / `ghidraLengthPacketsToVex` -/

theorem ghidraLengthPacketToVex_addr {p : LengthBlockPacket} {b : Vex.Raw.Block}
    (h : ghidraLengthPacketToVex p = .ok b) : b.address = p.entry := by
  unfold ghidraLengthPacketToVex at h
  simp only [Except.bind, bind] at h
  cases hcm : checkMarkSpans p.entry p.bodyMarks with
  | error _ => simp [hcm] at h
  | ok bodyLen =>
    simp only [hcm] at h
    by_cases hov : p.entry + bodyLen ≥ Vex.bitMod 64
    · simp [hov, throw, throwThe, MonadExceptOf.throw] at h
    simp only [hov, ↓reduceIte] at h
    cases hrm : p.retMark? with
    | none =>
      cases hi : p.instrs with
      | nil => simp [hrm, hi, throw, throwThe, MonadExceptOf.throw] at h
      | cons i rest =>
        cases rest with
        | cons _ _ => simp [hrm, hi, throw, throwThe, MonadExceptOf.throw] at h
        | nil =>
          simp only [hrm, hi] at h
          by_cases hpc : (i.pc == p.entry && i.size == bodyLen) = true
          · simp only [hpc, ↓reduceIte] at h
            have hpc' : i.pc = p.entry := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hpc; exact hpc.1
            split at h
            · by_cases hm : (p.bodyMarks == [⟨i.pc, i.size⟩]) = true
              · simp only [hm, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
                subst h; exact hpc'
              · simp [hm, throw, throwThe, MonadExceptOf.throw] at h
            · cases he : emitLengthOps (p.entry + bodyLen) i.ops { stmts := emitMarkSpans p.bodyMarks } with
              | error _ => simp [he] at h
              | ok e => simp only [he, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
          · simp [hpc, throw, throwThe, MonadExceptOf.throw] at h
    | some rm =>
      cases hi : p.instrs with
      | nil => simp [hrm, hi, throw, throwThe, MonadExceptOf.throw] at h
      | cons iBody rest =>
        cases rest with
        | nil => simp [hrm, hi, throw, throwThe, MonadExceptOf.throw] at h
        | cons iRet rest2 =>
          cases rest2 with
          | cons _ _ => simp [hrm, hi, throw, throwThe, MonadExceptOf.throw] at h
          | nil =>
            simp only [hrm, hi] at h
            by_cases h1 : (rm.len == 0 || rm.len > 15) = true
            · simp [h1, throw, throwThe, MonadExceptOf.throw] at h
            simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h2 : (rm.pc != p.entry + bodyLen) = true
            · simp [h2, throw, throwThe, MonadExceptOf.throw] at h
            simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h3 : rm.pc + rm.len ≥ Vex.bitMod 64
            · simp [h3, throw, throwThe, MonadExceptOf.throw] at h
            simp only [h3, ↓reduceIte] at h
            by_cases h4 : (iBody.pc == p.entry && iBody.size == bodyLen) = true
            · simp only [h4, ↓reduceIte] at h
              by_cases h5 : (iRet.pc == rm.pc && iRet.size == rm.len &&
                  iRet.ops == [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP]) = true
              · simp only [h5, ↓reduceIte] at h
                cases he : emitLengthOps rm.pc iBody.ops { stmts := emitMarkSpans p.bodyMarks } with
                | error _ => simp [he] at h
                | ok e => simp only [he, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
              · simp [h5, throw, throwThe, MonadExceptOf.throw] at h
            · simp [h4, throw, throwThe, MonadExceptOf.throw] at h

/-- Single-packet simulation for `ghidraLengthPacketToVex` (both `Ijk_Boring`/pure-`RET`
1-instr packets and split-`RET` 2-instr packets). -/
theorem ghidraLengthPacketToVex_sim {p : LengthBlockPacket} {b : Vex.Raw.Block}
    {r : Regs} {g : Vex.Guest} {s0 : State}
    (h : ghidraLengthPacketToVex p = .ok b)
    (hrel : LengthGuestRel r g) :
    match p.retMark?, p.instrs with
    | none, [i] =>
      i.pc = p.entry ∧
      ∃ flow vflow,
        i.step r = .ok flow ∧
        Vex.execBlock .regOnly {} b g s0 = .ok vflow ∧
        (match flow, vflow with
        | .done r', .done g' s' => LengthGuestRel r' g' ∧ s' = s0
        | .next pc' r', .next vpc' g' s' =>
          vpc' = pc' ∧ (pc' = i.pc + i.size ∨ pc' ∈ lengthOpTargets i.ops) ∧
          LengthGuestRel r' g' ∧ s' = s0
        | _, _ => False)
    | some rm, [iBody, iRet] =>
      iBody.pc = p.entry ∧ iRet.pc = rm.pc ∧ (∀ r', iRet.step r' = .ok (.done r')) ∧
      ∃ pc' r' vflow,
        iBody.step r = .ok (.next pc' r') ∧
        Vex.execBlock .regOnly {} b g s0 = .ok vflow ∧
        (match vflow with
        | .done g' s' => pc' = rm.pc ∧ LengthGuestRel r' g' ∧ s' = s0
        | .next vpc' g' s' =>
          vpc' = pc' ∧ pc' ∈ lengthOpTargets iBody.ops ∧ LengthGuestRel r' g' ∧ s' = s0)
    | _, _ => False := by
  unfold ghidraLengthPacketToVex at h
  simp only [Except.bind, bind] at h
  cases hcm : checkMarkSpans p.entry p.bodyMarks with
  | error _ => simp [hcm] at h
  | ok bodyLen =>
    simp only [hcm] at h
    by_cases hov : p.entry + bodyLen ≥ Vex.bitMod 64
    · simp [hov, throw, throwThe, MonadExceptOf.throw] at h
    have hftLt : p.entry + bodyLen < Vex.bitMod 64 := by omega
    simp only [hov, ↓reduceIte] at h
    cases hrm : p.retMark? with
    | none =>
      cases hi : p.instrs with
      | nil => simp [hrm, hi, throw, throwThe, MonadExceptOf.throw] at h
      | cons i rest =>
        cases rest with
        | cons _ _ => simp [hrm, hi, throw, throwThe, MonadExceptOf.throw] at h
        | nil =>
          simp only [hrm, hi] at h ⊢
          by_cases hpc : (i.pc == p.entry && i.size == bodyLen) = true
          · simp only [hpc, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hpc
            obtain ⟨hipc, hisz⟩ := hpc
            split at h
            · rename_i hretOps
              by_cases hm : (p.bodyMarks == [⟨i.pc, i.size⟩]) = true
              · simp only [hm, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
                subst h
                have hmEq : p.bodyMarks = [⟨i.pc, i.size⟩] := by simpa using hm
                rw [hmEq] at hcm
                have hsz : 0 < i.size ∧ i.size ≤ 15 := by
                  unfold checkMarkSpans checkMarkSpans.go at hcm
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Except.bind, bind] at hcm
                  by_cases hbad : (i.size == 0 || i.size > 15) = true
                  · simp [hbad, throw, throwThe, MonadExceptOf.throw] at hcm
                  · have h0 : ¬(i.size == 0) = true := fun h0 => hbad (by simp [h0])
                    have h0' : i.size ≠ 0 := by simpa using h0
                    have h1 : ¬(decide (i.size > 15) = true) := fun h1 => hbad (by simp [h1])
                    have h1' : ¬(i.size > 15) := by simpa using h1
                    omega
                exact ⟨hipc, .done r, .done g s0, by simp [Instr.step, hretOps],
                  emitRetBlock_exec hsz, hrel, rfl⟩
              · simp [hm, throw, throwThe, MonadExceptOf.throw] at h
            · rename_i hnotRet
              cases he : emitLengthOps (p.entry + bodyLen) i.ops { stmts := emitMarkSpans p.bodyMarks } with
              | error _ => simp [he] at h
              | ok e' =>
                simp only [he, pure, Except.pure, Except.ok.injEq] at h
                subst h
                have hrun0 : EmitRun .regOnly {} e'.types { stmts := emitMarkSpans p.bodyMarks } g g [] s0 s0 :=
                  ⟨by simp, emitMarkSpans_noExit p.bodyMarks, emitMarkSpans_exec hcm,
                    fun _ _ _ hm => by cases hm⟩
                have hrel0 : LengthEmitRel e'.types ⟨r, []⟩ { stmts := emitMarkSpans p.bodyMarks } g g [] s0 :=
                  ⟨hrun0, hrel.rdi_eq, hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
                    hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
                    hrel.ccBounds, (fun _ => hrel.flags_ok), (fun hc => by cases hc), fun _ => trivial⟩
                obtain ⟨pc', r', g', hexecOps, hgr, hvex⟩ := emitLengthOps_sim hrel0 he (List.prefix_refl _)
                have hstep : i.step r = .ok (.next pc' r') := by
                  unfold Instr.step
                  split
                  · rename_i hmatch; exact absurd hmatch hnotRet
                  · rw [hipc, hisz]; exact hexecOps
                rcases hvex with ⟨rfl, env', hstmts, _⟩ | ⟨htgt, hstmts⟩
                · refine ⟨hipc, .next (p.entry + bodyLen) r',
                    .next (p.entry + bodyLen) { g' with rip := p.entry + bodyLen } s0,
                    hstep, ?_, rfl, Or.inl (by rw [hipc, hisz]), hgr.withRip _, rfl⟩
                  simp [Vex.execBlock, hftLt, hstmts, Except.bind, bind]
                · refine ⟨hipc, .next pc' r', .next pc' g' s0, hstep, ?_, rfl, Or.inr htgt, hgr, rfl⟩
                  simp [Vex.execBlock, hftLt, hstmts, Except.bind, bind]
          · simp [hpc, throw, throwThe, MonadExceptOf.throw] at h
    | some rm =>
      cases hi : p.instrs with
      | nil => simp [hrm, hi, throw, throwThe, MonadExceptOf.throw] at h
      | cons iBody rest =>
        cases rest with
        | nil => simp [hrm, hi, throw, throwThe, MonadExceptOf.throw] at h
        | cons iRet rest2 =>
          cases rest2 with
          | cons _ _ => simp [hrm, hi, throw, throwThe, MonadExceptOf.throw] at h
          | nil =>
            simp only [hrm, hi] at h ⊢
            by_cases h1 : (rm.len == 0 || rm.len > 15) = true
            · simp [h1, throw, throwThe, MonadExceptOf.throw] at h
            have hrmSz : 0 < rm.len ∧ rm.len ≤ 15 := by
              have h0 : ¬(rm.len == 0) = true := fun h0 => h1 (by simp [h0])
              have h0' : rm.len ≠ 0 := by simpa using h0
              have hg : ¬(decide (rm.len > 15) = true) := fun hg => h1 (by simp [hg])
              have hg' : ¬(rm.len > 15) := by simpa using hg
              omega
            simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h2 : (rm.pc != p.entry + bodyLen) = true
            · simp [h2, throw, throwThe, MonadExceptOf.throw] at h
            have hrmPc : rm.pc = p.entry + bodyLen := by
              have : ¬(rm.pc != p.entry + bodyLen) = true := h2
              simpa [bne] using this
            simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h3 : rm.pc + rm.len ≥ Vex.bitMod 64
            · simp [h3, throw, throwThe, MonadExceptOf.throw] at h
            simp only [h3, ↓reduceIte] at h
            by_cases h4 : (iBody.pc == p.entry && iBody.size == bodyLen) = true
            · simp only [h4, ↓reduceIte] at h
              simp only [Bool.and_eq_true, beq_iff_eq] at h4
              obtain ⟨hibPc, hibSz⟩ := h4
              by_cases h5 : (iRet.pc == rm.pc && iRet.size == rm.len &&
                  iRet.ops == [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP]) = true
              · simp only [h5, ↓reduceIte] at h
                simp only [Bool.and_eq_true, beq_iff_eq] at h5
                obtain ⟨⟨hirPc, hirSz⟩, hirOps⟩ := h5
                cases he : emitLengthOps rm.pc iBody.ops { stmts := emitMarkSpans p.bodyMarks } with
                | error _ => simp [he] at h
                | ok e' =>
                  simp only [he, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  -- `emitLengthOps_sim` gives execution under `e'.types ++ [64, 64, 64, 64]`!
                  let typesFull := e'.types ++ [64, 64, 64, 64]
                  have hrun0 : EmitRun .regOnly {} typesFull { stmts := emitMarkSpans p.bodyMarks } g g [] s0 s0 :=
                    ⟨by simp [typesFull], emitMarkSpans_noExit p.bodyMarks, emitMarkSpans_exec hcm,
                      fun _ _ _ hm => by cases hm⟩
                  have hrel0 : LengthEmitRel typesFull ⟨r, []⟩ { stmts := emitMarkSpans p.bodyMarks } g g [] s0 :=
                    ⟨hrun0, hrel.rdi_eq, hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
                      hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
                      hrel.ccBounds, (fun _ => hrel.flags_ok), (fun hc => by cases hc), fun _ => trivial⟩
                  obtain ⟨pc', r', g', hexecOps, hgr, hvex⟩ := emitLengthOps_sim hrel0 he (by simp [typesFull])
                  have hnotRet : iBody.ops ≠ [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] := by
                    intro heq; rw [heq] at he; cases he
                  have hstepBody : iBody.step r = .ok (.next pc' r') := by
                    unfold Instr.step
                    split
                    · rename_i hmatch; exact absurd hmatch hnotRet
                    · rw [hibPc, hibSz, ← hrmPc]; exact hexecOps
                  have hstepRet : ∀ r1, iRet.step r1 = .ok (.done r1) := fun r1 => by
                    simp [Instr.step, hirOps]
                  obtain ⟨htRet, htypes, hsplit⟩ := appendRetSuffix_split e' rm.pc rm.len hrmSz
                  rcases hvex with ⟨rfl, env', hstmts, henvLt⟩ | ⟨htgt, hstmts⟩
                  · dsimp only [typesFull] at hstmts
                    have hchk : ∀ k, k < 4 →
                        Vex.checkRetTemp (e'.types ++ [64, 64, 64, 64]) env' (e'.types.length + k) = .ok () := by
                      intro k hk
                      have hget : (e'.types ++ [64, 64, 64, 64])[e'.types.length + k]? = some 64 := by
                        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
                        match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
                      have hnf : (env'.find? (·.1 == e'.types.length + k)).isSome = false :=
                        find?_none_of_lt (bound := e'.types.length + k)
                          (fun id w v hm => Nat.lt_of_lt_of_le (henvLt id w v hm) (Nat.le_add_right _ k))
                      simp [Vex.checkRetTemp, hget, hnf, pure, Except.pure]
                    have hchk0 : Vex.checkRetTemp (e'.types ++ [64, 64, 64, 64]) env' e'.types.length = .ok () := by
                      simpa using hchk 0 (by omega)
                    have hct : Vex.checkRetTemps (e'.types ++ [64, 64, 64, 64]) env'
                        ⟨rm.pc, rm.len, e'.types.length, e'.types.length + 1,
                         e'.types.length + 2, e'.types.length + 3⟩ = .ok () := by
                      simp [Vex.checkRetTemps, hchk0, hchk 1 (by omega),
                        hchk 2 (by omega), hchk 3 (by omega), Except.bind, bind]
                    refine ⟨hibPc, hirPc, hstepRet, rm.pc, r', .done g' s0, hstepBody, ?_, rfl, hgr, rfl⟩
                    simp [Vex.execBlock, htRet, hsplit, htypes, hstmts, hct, Except.bind, bind, pure, Except.pure]
                  · dsimp only [typesFull] at hstmts
                    refine ⟨hibPc, hirPc, hstepRet, pc', r', .next pc' g' s0, hstepBody, ?_, rfl, htgt, hgr, rfl⟩
                    simp [Vex.execBlock, htRet, hsplit, htypes, hstmts, Except.bind, bind]
              · simp [h5, throw, throwThe, MonadExceptOf.throw] at h
            · simp [h4, throw, throwThe, MonadExceptOf.throw] at h

private theorem find?_flatten_mem {ps : List LengthBlockPacket} {p : LengthBlockPacket}
    {i : Instr}
    (hdist : checkDistinctNat ((lengthPacketsToInstrs ps).map (·.pc)) = .ok ())
    (hp : p ∈ ps) (hi : i ∈ p.instrs) :
    (lengthPacketsToInstrs ps).find? (·.pc == i.pc) = some i := by
  have hmem : i ∈ lengthPacketsToInstrs ps := by
    unfold lengthPacketsToInstrs
    exact List.mem_flatten.mpr ⟨p.instrs, List.mem_map_of_mem hp, hi⟩
  have hgo : ∀ (xs : List Instr), checkDistinctNat (xs.map (·.pc)) = .ok () → i ∈ xs →
      xs.find? (·.pc == i.pc) = some i := by
    intro xs
    induction xs with
    | nil => intro _ hm; cases hm
    | cons x rest ih =>
      intro hd hm
      simp only [List.map_cons, checkDistinctNat] at hd
      by_cases hc : (rest.map (·.pc)).contains x.pc = true
      · simp only [hc, ↓reduceIte] at hd; cases hd
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hd
      rcases List.mem_cons.mp hm with rfl | htl
      · simp only [List.find?_cons, beq_self_eq_true]
      · have hne : x.pc ≠ i.pc := fun heq => hc (List.contains_iff_mem.mpr (heq ▸ List.mem_map_of_mem htl))
        simp only [List.find?_cons, beq_false_of_ne hne]
        exact ih hd htl
  exact hgo (lengthPacketsToInstrs ps) hdist hmem

theorem checkTargetsDisjoint_mem {forbidden targets : List Nat}
    (h : checkTargetsDisjoint forbidden targets = .ok ()) :
    ∀ t ∈ targets, forbidden.contains t = false := by
  induction targets with
  | nil => intro _ hm; cases hm
  | cons t rest ih =>
    unfold checkTargetsDisjoint at h
    by_cases hc : forbidden.contains t = true
    · simp only [hc, ↓reduceIte] at h; cases h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      intro x hm
      rcases List.mem_cons.mp hm with rfl | htl
      · exact Bool.eq_false_iff.mpr hc
      · exact ih h x htl

theorem checkPacketTargetsDisjoint_mem {forbidden : List Nat} {ps : List LengthBlockPacket}
    (h : checkPacketTargetsDisjoint forbidden ps = .ok ()) :
    (∀ p ∈ ps, ∀ i ∈ p.instrs, ∀ t ∈ lengthOpTargets i.ops, forbidden.contains t = false) ∧
    (∀ p ∈ ps, p.retMark?.isNone = true → ∀ i ∈ p.instrs, forbidden.contains (i.pc + i.size) = false) := by
  induction ps with
  | nil => exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | cons p rest ih =>
    unfold checkPacketTargetsDisjoint at h
    simp only [Except.bind, bind] at h
    cases h1 : checkTargetsDisjoint forbidden ((p.instrs.map fun i => lengthOpTargets i.ops).flatten) with
    | error _ => simp [h1] at h
    | ok _ =>
      simp only [h1] at h
      by_cases hnone : p.retMark?.isNone = true
      · simp only [hnone, ↓reduceIte] at h
        cases h2 : checkTargetsDisjoint forbidden (p.instrs.map fun i => i.pc + i.size) with
        | error _ => simp [h2] at h
        | ok _ =>
          simp only [h2] at h
          obtain ⟨ih1, ih2⟩ := ih h
          refine ⟨fun q hq i hi t ht => ?_, fun q hq hqn i hi => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | htl
            · exact checkTargetsDisjoint_mem h1 t
                (List.mem_flatten.mpr ⟨lengthOpTargets i.ops, List.mem_map_of_mem hi, ht⟩)
            · exact ih1 q htl i hi t ht
          · rcases List.mem_cons.mp hq with rfl | htl
            · exact checkTargetsDisjoint_mem h2 (i.pc + i.size) (List.mem_map_of_mem hi)
            · exact ih2 q htl hqn i hi
      · simp only [hnone, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := ih h
        refine ⟨fun q hq i hi t ht => ?_, fun q hq hqn i hi => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | htl
          · exact checkTargetsDisjoint_mem h1 t
              (List.mem_flatten.mpr ⟨lengthOpTargets i.ops, List.mem_map_of_mem hi, ht⟩)
          · exact ih1 q htl i hi t ht
        · rcases List.mem_cons.mp hq with rfl | htl
          · exact absurd hqn hnone
          · exact ih2 q htl hqn i hi

private theorem unpack_ghidraLengthPacketsToVex {ps : List LengthBlockPacket} {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthPacketsToVex ps = .ok blocks) :
    let internalRetPcs := ps.filterMap fun p => p.retMark?.map (·.pc)
    checkDistinctNat (ps.map (·.entry)) = .ok () ∧
    checkDistinctNat ((lengthPacketsToInstrs ps).map (·.pc)) = .ok () ∧
    internalRetPcs.contains 0 = false ∧
    (∀ p ∈ ps, ∀ i ∈ p.instrs, ∀ t ∈ lengthOpTargets i.ops, internalRetPcs.contains t = false) ∧
    (∀ p ∈ ps, p.retMark?.isNone = true → ∀ i ∈ p.instrs, internalRetPcs.contains (i.pc + i.size) = false) ∧
    ps.mapM ghidraLengthPacketToVex = .ok blocks := by
  unfold ghidraLengthPacketsToVex at htr
  simp only [Except.bind, bind] at htr
  by_cases hemp : ps.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw] at htr
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at htr
  cases hdE : checkDistinctNat (ps.map (·.entry)) with
  | error _ => simp [hdE] at htr
  | ok uE =>
    cases uE; simp only [hdE] at htr
    cases hdF : checkDistinctNat ((lengthPacketsToInstrs ps).map (·.pc)) with
    | error _ => simp [hdF] at htr
    | ok uF =>
      cases uF; simp only [hdF] at htr
      by_cases h0 : (ps.filterMap fun p => p.retMark?.map (·.pc)).contains 0 = true
      · simp only [h0, ↓reduceIte] at htr; cases htr
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at htr
      cases hdisj : checkPacketTargetsDisjoint (ps.filterMap fun p => p.retMark?.map (·.pc)) ps with
      | error _ => simp [hdisj] at htr
      | ok uD =>
        cases uD; simp only [hdisj] at htr
        obtain ⟨hNoCbr, hNoFt⟩ := checkPacketTargetsDisjoint_mem hdisj
        exact ⟨rfl, rfl, Bool.eq_false_iff.mpr h0, hNoCbr, hNoFt, htr⟩

/-- General reflection for `ghidraLengthPacketsToVex`: any VEX execution in `fuel` blocks
is simulated by `execute (lengthPacketsToInstrs ps)` in `≤ fuel + 1` steps. -/
theorem ghidraLengthPacketsToVex_vex_to_ghidra {ps : List LengthBlockPacket} {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthPacketsToVex ps = .ok blocks) :
    ∀ (fuel fuelG pc : Nat) {r : Regs} {g g' : Vex.Guest} {s0 s' : State},
      fuel + 1 ≤ fuelG →
      LengthGuestRel r g →
      Vex.execute .regOnly blocks {} fuel pc g s0 = .ok (g', s') →
      s' = s0 ∧ ∃ r', execute (lengthPacketsToInstrs ps) fuelG pc r = .ok r' ∧ LengthGuestRel r' g' := by
  obtain ⟨_, hdist, _, _, _, hmap⟩ := unpack_ghidraLengthPacketsToVex htr
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hex; cases hex
  | succ n ih =>
    intro fuelG pc r g g' s0 s' hle hrel hex
    unfold Vex.execute at hex
    have hfind := find?_mapM_ok (p := fun p : LengthBlockPacket => p.entry == pc)
      (q := fun b : Vex.Raw.Block => b.address == pc) hmap
      (fun p b hp => by rw [ghidraLengthPacketToVex_addr hp])
    cases hfb : blocks.find? (·.address == pc) with
    | none => simp [hfb, throw, throwThe, MonadExceptOf.throw] at hex
    | some b =>
      cases hfp : ps.find? (·.entry == pc) with
      | none => simp [hfp, hfb] at hfind
      | some p =>
        simp only [hfp, hfb] at hfind hex
        have hpMem := List.mem_of_find?_eq_some hfp
        have hpEntry : p.entry = pc := by simpa [beq_iff_eq] using List.find?_some hfp
        have hsim := ghidraLengthPacketToVex_sim (s0 := s0) hfind hrel
        cases hrm : p.retMark? with
        | none =>
          cases hi : p.instrs with
          | nil => simp [hrm, hi] at hsim
          | cons i rest =>
            cases rest with
            | cons _ _ => simp [hrm, hi] at hsim
            | nil =>
              simp only [hrm, hi] at hsim
              obtain ⟨hipc, flow, vflow, hstep, hvstep, hmatch⟩ := hsim
              simp only [hvstep, Except.bind, bind] at hex
              have hfindI : (lengthPacketsToInstrs ps).find? (·.pc == pc) = some i := by
                rw [← hpEntry, ← hipc]
                exact find?_flatten_mem hdist hpMem (by simp [hi])
              cases vflow with
              | done gf sf =>
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hex
                rcases hex with ⟨rfl, rfl⟩
                cases flow with
                | next _ _ => exact False.elim hmatch
                | done r1 =>
                  obtain ⟨hrel1, rfl⟩ := hmatch
                  obtain ⟨fg1, rfl⟩ : ∃ k, fuelG = k + 1 := ⟨fuelG - 1, by omega⟩
                  exact ⟨rfl, r1, by simp only [execute, hfindI, hstep, Except.bind, bind, pure, Except.pure], hrel1⟩
              | next vpc gm sm =>
                cases flow with
                | done _ => exact False.elim hmatch
                | next pc' r1 =>
                  obtain ⟨hvEq, _, hrel1, hsEq⟩ := hmatch
                  subst vpc; subst sm
                  obtain ⟨fg1, rfl⟩ : ∃ k, fuelG = k + 1 := ⟨fuelG - 1, by omega⟩
                  obtain ⟨rfl, rFin, hexG, hrelFin⟩ := ih fg1 pc' (by omega) hrel1 hex
                  exact ⟨rfl, rFin, by simp only [execute, hfindI, hstep, hexG, Except.bind, bind], hrelFin⟩
        | some rm =>
          cases hi : p.instrs with
          | nil => simp [hrm, hi] at hsim
          | cons iBody rest =>
            cases rest with
            | nil => simp [hrm, hi] at hsim
            | cons iRet rest2 =>
              cases rest2 with
              | cons _ _ => simp [hrm, hi] at hsim
              | nil =>
                simp only [hrm, hi] at hsim
                obtain ⟨hibPc, hirPc, hstepRet, pc', r1, vflow, hstepBody, hvstep, hmatch⟩ := hsim
                simp only [hvstep, Except.bind, bind] at hex
                have hfindBody : (lengthPacketsToInstrs ps).find? (·.pc == pc) = some iBody := by
                  rw [← hpEntry, ← hibPc]
                  exact find?_flatten_mem hdist hpMem (by simp [hi])
                cases vflow with
                | done gf sf =>
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hex
                  rcases hex with ⟨rfl, rfl⟩
                  obtain ⟨rfl, hrel1, rfl⟩ := hmatch
                  have hfindRet : (lengthPacketsToInstrs ps).find? (·.pc == rm.pc) = some iRet := by
                    rw [← hirPc]
                    exact find?_flatten_mem hdist hpMem (by simp [hi])
                  obtain ⟨fg2, rfl⟩ : ∃ k, fuelG = k + 2 := ⟨fuelG - 2, by omega⟩
                  exact ⟨rfl, r1, by simp only [execute, hfindBody, hstepBody, hfindRet, hstepRet, Except.bind, bind, pure, Except.pure], hrel1⟩
                | next vpc gm sm =>
                  obtain ⟨hvEq, _, hrel1, hsEq⟩ := hmatch
                  subst vpc; subst sm
                  obtain ⟨fg1, rfl⟩ : ∃ k, fuelG = k + 1 := ⟨fuelG - 1, by omega⟩
                  obtain ⟨rfl, rFin, hexG, hrelFin⟩ := ih fg1 pc' (by omega) hrel1 hex
                  exact ⟨rfl, rFin, by simp only [execute, hfindBody, hstepBody, hexG, Except.bind, bind], hrelFin⟩

/-- General preservation for `ghidraLengthPacketsToVex`: any terminating Ghidra execution on
`lengthPacketsToInstrs ps` starting at a non-internal PC (such as `0`) is simulated in `≤ fuel`
VEX block steps by `ghidraLengthPacketsToVex ps`. -/
theorem ghidraLengthPacketsToVex_ghidra_to_vex {ps : List LengthBlockPacket} {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthPacketsToVex ps = .ok blocks) :
    ∀ (fuel pc : Nat) {r r' : Regs} {g : Vex.Guest} (s0 : State),
      (ps.filterMap fun p => p.retMark?.map (·.pc)).contains pc = false →
      LengthGuestRel r g →
      execute (lengthPacketsToInstrs ps) fuel pc r = .ok r' →
      ∃ g', Vex.execute .regOnly blocks {} fuel pc g s0 = .ok (g', s0) ∧ LengthGuestRel r' g' := by
  obtain ⟨_, hdist, _, hNoCbr, hNoFt, hmap⟩ := unpack_ghidraLengthPacketsToVex htr
  have hInEntries : ∀ (p : LengthBlockPacket) (i : Instr) (b : Vex.Raw.Block),
      p ∈ ps → i ∈ p.instrs → ghidraLengthPacketToVex p = .ok b →
      i.pc = p.entry ∨ ∃ rm, p.retMark? = some rm ∧ i.pc = rm.pc := by
    intro p i b _ hi htrp
    have hsim := ghidraLengthPacketToVex_sim (r := { rdi := 0 }) (g := { rdi := 0 }) (s0 := {}) htrp (lengthGuestRel_init 0)
    cases hrm : p.retMark? with
    | none =>
      cases hpi : p.instrs with
      | nil => simp [hrm, hpi] at hsim
      | cons i0 rest =>
        cases rest with
        | cons _ _ => simp [hrm, hpi] at hsim
        | nil =>
          simp only [hrm, hpi] at hsim
          rw [hpi] at hi; rcases List.mem_singleton.mp hi with rfl
          exact Or.inl hsim.1
    | some rm =>
      cases hpi : p.instrs with
      | nil => simp [hrm, hpi] at hsim
      | cons iBody rest =>
        cases rest with
        | nil => simp [hrm, hpi] at hsim
        | cons iRet rest2 =>
          cases rest2 with
          | cons _ _ => simp [hrm, hpi] at hsim
          | nil =>
            simp only [hrm, hpi] at hsim
            rw [hpi] at hi
            rcases List.mem_cons.mp hi with rfl | hm2
            · exact Or.inl hsim.1
            · rcases List.mem_singleton.mp hm2 with rfl
              exact Or.inr ⟨rm, rfl, hsim.2.1⟩
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hex; cases hex
  | succ n ih =>
    intro pc r r' g s0 hnotRet hrel hex
    unfold execute at hex
    unfold Vex.execute
    have hfind := find?_mapM_ok (p := fun p : LengthBlockPacket => p.entry == pc)
      (q := fun b : Vex.Raw.Block => b.address == pc) hmap
      (fun p b hp => by rw [ghidraLengthPacketToVex_addr hp])
    cases hfp : ps.find? (·.entry == pc) with
    | none =>
      cases hfi : (lengthPacketsToInstrs ps).find? (·.pc == pc) with
      | none => simp [hfi, throw, throwThe, MonadExceptOf.throw] at hex
      | some i =>
        have hiMem := List.mem_of_find?_eq_some hfi
        have hiPc : i.pc = pc := by simpa [beq_iff_eq] using List.find?_some hfi
        unfold lengthPacketsToInstrs at hiMem
        obtain ⟨is, hisMem, hiIn⟩ := List.mem_flatten.mp hiMem
        obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hisMem
        have htrp : ∃ b, ghidraLengthPacketToVex p = .ok b := by
          have : ∀ (qs : List LengthBlockPacket) (bs : List Vex.Raw.Block),
              qs.mapM ghidraLengthPacketToVex = .ok bs → p ∈ qs → ∃ b, ghidraLengthPacketToVex p = .ok b := by
            intro qs
            induction qs with
            | nil => intro _ _ hm; cases hm
            | cons q qt ihq =>
              intro bs hm hmem
              simp only [List.mapM_cons, Except.bind, bind] at hm
              cases hq : ghidraLengthPacketToVex q with
              | error _ => simp [hq] at hm
              | ok b1 =>
                simp only [hq] at hm
                cases hqt : qt.mapM ghidraLengthPacketToVex with
                | error _ => simp [hqt] at hm
                | ok bt =>
                  rcases List.mem_cons.mp hmem with rfl | htl
                  · exact ⟨b1, hq⟩
                  · exact ihq bt hqt htl
          exact this ps blocks hmap hpMem
        obtain ⟨b, htrp⟩ := htrp
        rcases hInEntries p i b hpMem hiIn htrp with he1 | ⟨rm, hrm, he2⟩
        · have hbeq : (p.entry == pc) = true := by rw [← he1, hiPc]; simp
          exact absurd hbeq (List.find?_eq_none.mp hfp p hpMem)
        · have hmemRet : pc ∈ ps.filterMap fun q => q.retMark?.map (·.pc) :=
            List.mem_filterMap.mpr ⟨p, hpMem, by simp [hrm, ← he2, hiPc]⟩
          have hcTrue : (ps.filterMap fun q => q.retMark?.map (·.pc)).contains pc = true :=
            List.contains_iff_mem.mpr hmemRet
          rw [hnotRet] at hcTrue; cases hcTrue
    | some p =>
      cases hfb : blocks.find? (·.address == pc) with
      | none => simp [hfp, hfb] at hfind
      | some b =>
        simp only [hfp, hfb] at hfind ⊢
        have hpMem := List.mem_of_find?_eq_some hfp
        have hpEntry : p.entry = pc := by simpa [beq_iff_eq] using List.find?_some hfp
        have hsim := ghidraLengthPacketToVex_sim (s0 := s0) hfind hrel
        cases hrm : p.retMark? with
        | none =>
          cases hi : p.instrs with
          | nil => simp [hrm, hi] at hsim
          | cons i rest =>
            cases rest with
            | cons _ _ => simp [hrm, hi] at hsim
            | nil =>
              simp only [hrm, hi] at hsim
              obtain ⟨hipc, flow, vflow, hstep, hvstep, hmatch⟩ := hsim
              have hfindI : (lengthPacketsToInstrs ps).find? (·.pc == pc) = some i := by
                rw [← hpEntry, ← hipc]
                exact find?_flatten_mem hdist hpMem (by simp [hi])
              simp only [hfindI, hstep, hvstep, Except.bind, bind] at hex ⊢
              cases flow with
              | done r1 =>
                simp only [pure, Except.pure, Except.ok.injEq] at hex; subst hex
                cases vflow with
                | next _ _ _ => exact False.elim hmatch
                | done gf sf =>
                  obtain ⟨hrel1, rfl⟩ := hmatch
                  exact ⟨gf, rfl, hrel1⟩
              | next pc' r1 =>
                cases vflow with
                | done _ _ => exact False.elim hmatch
                | next vpc gm sm =>
                  obtain ⟨hvEq, hpcKind, hrel1, hsEq⟩ := hmatch
                  subst vpc; subst sm
                  have hnextNotRet : (ps.filterMap fun q => q.retMark?.map (·.pc)).contains pc' = false := by
                    rcases hpcKind with rfl | htgt
                    · exact hNoFt p hpMem (by simp [hrm]) i (by simp [hi])
                    · exact hNoCbr p hpMem i (by simp [hi]) pc' htgt
                  exact ih pc' s0 hnextNotRet hrel1 hex
        | some rm =>
          cases hi : p.instrs with
          | nil => simp [hrm, hi] at hsim
          | cons iBody rest =>
            cases rest with
            | nil => simp [hrm, hi] at hsim
            | cons iRet rest2 =>
              cases rest2 with
              | cons _ _ => simp [hrm, hi] at hsim
              | nil =>
                simp only [hrm, hi] at hsim
                obtain ⟨hibPc, hirPc, hstepRet, pc', r1, vflow, hstepBody, hvstep, hmatch⟩ := hsim
                have hfindBody : (lengthPacketsToInstrs ps).find? (·.pc == pc) = some iBody := by
                  rw [← hpEntry, ← hibPc]
                  exact find?_flatten_mem hdist hpMem (by simp [hi])
                simp only [hfindBody, hstepBody, hvstep, Except.bind, bind] at hex ⊢
                cases vflow with
                | done gf sf =>
                  obtain ⟨rfl, hrel1, rfl⟩ := hmatch
                  cases n with
                  | zero => cases hex
                  | succ n' =>
                    have hfindRet : (lengthPacketsToInstrs ps).find? (·.pc == rm.pc) = some iRet := by
                      rw [← hirPc]
                      exact find?_flatten_mem hdist hpMem (by simp [hi])
                    simp only [execute, hfindRet, hstepRet, Except.bind, bind, pure, Except.pure, Except.ok.injEq] at hex
                    subst hex
                    exact ⟨gf, rfl, hrel1⟩
                | next vpc gm sm =>
                  obtain ⟨hvEq, htgt, hrel1, hsEq⟩ := hmatch
                  subst vpc; subst sm
                  have hnextNotRet : (ps.filterMap fun q => q.retMark?.map (·.pc)).contains pc' = false :=
                    hNoCbr p hpMem iBody (by simp [hi]) pc' htgt
                  exact ih pc' s0 hnextNotRet hrel1 hex

/-- Direct preservation for `ghidraLengthPacketsToVex` at entry `0` over all `UInt64`. -/
theorem ghidraLengthPacketsToVex_preserves_ok {σ : Type} {ps : List LengthBlockPacket}
    {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthPacketsToVex ps = .ok blocks)
    {fuel : Nat} {x : UInt64} {r' : Regs} (caller : σ)
    (hok : execute (lengthPacketsToInstrs ps) fuel 0 { rdi := x.toNat } = .ok r') :
    Vex.runLength blocks fuel x caller = .ok ((r'.rax % modulus 4).toUInt64, caller) := by
  obtain ⟨_, _, h0, _, _, _⟩ := unpack_ghidraLengthPacketsToVex htr
  obtain ⟨g', hvx, hgr⟩ :=
    ghidraLengthPacketsToVex_ghidra_to_vex htr fuel 0 {} h0 (lengthGuestRel_init x) hok
  unfold Vex.runLength
  simp [hvx, hgr.rax_eq, modulus, Vex.bitMod, Except.bind, bind, pure, Except.pure]

/-- Direct reflection for `ghidraLengthPacketsToVex` at entry `0` over all `UInt64`. -/
theorem ghidraLengthPacketsToVex_reflects_ok {σ : Type} {ps : List LengthBlockPacket}
    {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthPacketsToVex ps = .ok blocks)
    {fuel fuelG : Nat} {x n : UInt64} {caller caller' : σ}
    (hle : fuel + 1 ≤ fuelG)
    (hok : Vex.runLength blocks fuel x caller = .ok (n, caller')) :
    caller' = caller ∧
    ∃ r', execute (lengthPacketsToInstrs ps) fuelG 0 { rdi := x.toNat } = .ok r' ∧
      n = (r'.rax % modulus 4).toUInt64 := by
  unfold Vex.runLength at hok
  cases hvx : Vex.execute .regOnly blocks {} fuel 0 { rdi := x.toNat } {} with
  | error _ => simp [hvx, Except.bind, bind] at hok
  | ok p =>
    rcases p with ⟨g', s'⟩
    simp only [hvx, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨hn, hcal⟩ := hok
    obtain ⟨_, r', hgh, hgr⟩ :=
      ghidraLengthPacketsToVex_vex_to_ghidra htr fuel fuelG 0 hle (lengthGuestRel_init x) hvx
    exact ⟨hcal.symm, r', hgh, by rw [← hn, hgr.rax_eq]; rfl⟩

/-- Combined preservation and reflection for raw `ghidraLengthToVex` at entry `0`. -/
theorem ghidraLengthToVex_checked_iff {prog : List Instr} {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthToVex prog = .ok blocks)
    {σ : Type} {x : UInt64} {caller : σ} {fuel : Nat} {res : UInt64} :
    Vex.runLength blocks fuel x caller = .ok (res, caller) ↔
    ∃ r, execute prog fuel 0 { rdi := x.toNat } = .ok r ∧
      (r.rax % modulus 4).toUInt64 = res :=
  ⟨fun hv => let ⟨_, r, hex, hrax⟩ := ghidraLengthToVex_reflects_ok htr hv
      ⟨r, hex, hrax.symm⟩,
   fun ⟨_, hex, hrax⟩ => hrax ▸ ghidraLengthToVex_preserves_ok htr caller hex⟩

/-- Public-header reflection form for packet `ghidraLengthPacketsToVex` at entry `0`. -/
theorem ghidraLengthPacketsToVex_checked_reflects_ok {pkts : List LengthBlockPacket}
    {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthPacketsToVex pkts = .ok blocks)
    {σ : Type} {x : UInt64} {caller : σ} {fuelV fuelG : Nat} {res : UInt64}
    (hfuel : fuelV + 1 ≤ fuelG)
    (hv : Vex.runLength blocks fuelV x caller = .ok (res, caller)) :
    ∃ r, execute (lengthPacketsToInstrs pkts) fuelG 0 { rdi := x.toNat } = .ok r ∧
      (r.rax % modulus 4).toUInt64 = res :=
  let ⟨_, r, hex, hrax⟩ := ghidraLengthPacketsToVex_reflects_ok htr hfuel hv
  ⟨r, hex, hrax.symm⟩

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
