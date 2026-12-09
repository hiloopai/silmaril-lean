module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateLength
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexBits
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexLength
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.GhidraToVexLength

/-! # General semantic preservation for `vexToGhidraLength` (VEX IR → Ghidra `Varint.PCode`)

Proves for *any* VEX `List Vex.Raw.Block` accepted by `vexToGhidraLength` that every
expression, lazy-flag commit, conditional branch, `RET` suffix, and multi-step execution
is faithfully preserved by the Ghidra `Varint.execute` interpreter, and derives both
round-trip preservation theorems (`V → G → V` and `G → V → G`) by composition. -/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Codec (Layout State)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.VexToGhidra

/-! ## Pure op execution and append lemmas for Ghidra `Varint.PCode` -/

@[expose] def runPureOps : List Op → Scratch → Except Fault Scratch
  | [], s => .ok s
  | .unary op dst a :: rest, s => do
    unless op.widths dst.size a.size do throw .badWidth
    let v := op.eval a.size (← s.read a)
    runPureOps rest (← s.write dst v)
  | .binary op dst a b :: rest, s => do
    unless op.widths dst.size a.size b.size do throw .badWidth
    let v := op.eval a.size (← s.read a) (← s.read b)
    runPureOps rest (← s.write dst v)
  | _, _ => .error .unsupported

theorem runPureOps_append {xs ys : List Op} {s s1 : Scratch}
    (hx : runPureOps xs s = .ok s1) :
    runPureOps (xs ++ ys) s = runPureOps ys s1 := by
  induction xs generalizing s with
  | nil => cases hx; rfl
  | cons op rest ih =>
    cases op with
    | unary uop dst a =>
      simp only [List.cons_append, runPureOps] at hx ⊢
      by_cases hw : uop.widths dst.size a.size = true
      · simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hr : s.read a with
        | error _ => simp [hr] at hx
        | ok va =>
          simp only [hr] at hx ⊢
          cases hwr : s.write dst (uop.eval a.size va) with
          | error _ => simp [hwr] at hx
          | ok s' => simp only [hwr] at hx ⊢; exact ih hx
      · simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
    | binary bop dst a b =>
      simp only [List.cons_append, runPureOps] at hx ⊢
      by_cases hw : bop.widths dst.size a.size b.size = true
      · simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hra : s.read a with
        | error _ => simp [hra] at hx
        | ok va =>
          simp only [hra] at hx ⊢
          cases hrb : s.read b with
          | error _ => simp [hrb] at hx
          | ok vb =>
            simp only [hrb] at hx ⊢
            cases hwr : s.write dst (bop.eval a.size va vb) with
            | error _ => simp [hwr] at hx
            | ok s' => simp only [hwr] at hx ⊢; exact ih hx
      · simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
    | CBRANCH _ _ | LOAD_RAM _ _ | RETURN _ => cases hx

theorem executeOps_pure_append {ft : Nat} {xs ys : List Op} {s s1 : Scratch}
    (hx : runPureOps xs s = .ok s1) :
    executeOps ft (xs ++ ys) s = executeOps ft ys s1 := by
  induction xs generalizing s with
  | nil => cases hx; rfl
  | cons op rest ih =>
    cases op with
    | unary uop dst a =>
      simp only [List.cons_append, runPureOps, executeOps] at hx ⊢
      by_cases hw : uop.widths dst.size a.size = true
      · simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hr : s.read a with
        | error _ => simp [hr] at hx
        | ok va =>
          simp only [hr] at hx ⊢
          cases hwr : s.write dst (uop.eval a.size va) with
          | error _ => simp [hwr] at hx
          | ok s' => simp only [hwr] at hx ⊢; exact ih hx
      · simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
    | binary bop dst a b =>
      simp only [List.cons_append, runPureOps, executeOps] at hx ⊢
      by_cases hw : bop.widths dst.size a.size b.size = true
      · simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hra : s.read a with
        | error _ => simp [hra] at hx
        | ok va =>
          simp only [hra] at hx ⊢
          cases hrb : s.read b with
          | error _ => simp [hrb] at hx
          | ok vb =>
            simp only [hrb] at hx ⊢
            cases hwr : s.write dst (bop.eval a.size va vb) with
            | error _ => simp [hwr] at hx
            | ok s' => simp only [hwr] at hx ⊢; exact ih hx
      · simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
    | CBRANCH _ _ | LOAD_RAM _ _ | RETURN _ => cases hx

theorem runPureOps_unary (op : Unary) (v : Nat) {dst a : Varnode} {rest : List Op}
    {s s1 : Scratch} {va : Nat}
    (hr : s.read a = .ok va)
    (hwr : s.write dst v = .ok s1)
    (hw : op.widths dst.size a.size = true)
    (hev : op.eval a.size va = v) :
    runPureOps (.unary op dst a :: rest) s = runPureOps rest s1 := by
  simp [runPureOps, hw, hr, hev, hwr, Except.bind, bind]

theorem runPureOps_binary (op : Binary) (v : Nat) {dst a b : Varnode} {rest : List Op}
    {s s1 : Scratch} {va vb : Nat}
    (hra : s.read a = .ok va) (hrb : s.read b = .ok vb)
    (hwr : s.write dst v = .ok s1)
    (hw : op.widths dst.size a.size b.size = true)
    (hev : op.eval a.size va vb = v) :
    runPureOps (.binary op dst a b :: rest) s = runPureOps rest s1 := by
  simp [runPureOps, hw, hra, hrb, hev, hwr, Except.bind, bind]

theorem scratch_write_u {s : Scratch} {off n v : Nat}
    (hmod : off % 8 = 0) (hn : n = 1 ∨ n = 4 ∨ n = 8) :
    s.write (.u off n) v = .ok { s with temps := (off, n, v) :: s.temps } := by
  have hc : (off % 8 == 0 && decide (n ∈ [1, 4, 8])) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨hmod, by rcases hn with rfl | rfl | rfl <;> decide⟩
  simp only [Scratch.write, hc, ↓reduceIte]

theorem scratch_read_u_eq {s : Scratch} {off n v : Nat} :
    ({ s with temps := (off, n, v) :: s.temps } : Scratch).read (.u off n) = .ok v := by
  simp [Scratch.read, List.find?, pure, Except.pure]

theorem scratch_read_u_ne {s : Scratch} {off off' n n' v : Nat} (hne : off ≠ off') :
    ({ s with temps := (off, n, v) :: s.temps } : Scratch).read (.u off' n') = s.read (.u off' n') := by
  simp [Scratch.read, List.find?, beq_false_of_ne hne]

theorem scratch_read_u_ne_regs (r1 r2 : Regs) {ts : List (Nat × Nat × Nat)}
    {off off' n n' v : Nat} (hne : off ≠ off') :
    ({ regs := r1, temps := (off, n, v) :: ts } : Scratch).read (.u off' n') =
      ({ regs := r2, temps := ts } : Scratch).read (.u off' n') := by
  simp [Scratch.read, List.find?, beq_false_of_ne hne]

theorem scratch_read_k {s : Scratch} {n v : Nat} (hn : n = 1 ∨ n = 4 ∨ n = 8) (hv : v < modulus n) :
    s.read (.k n v) = .ok v := by
  have hmem : n ∈ [1, 4, 8] := by rcases hn with rfl | rfl | rfl <;> decide
  simp [Scratch.read, hmem, hv]

/-! ## Helper bit lemmas for `VexToGhidra` combinators -/

theorem bitTest_eq_div_and (x k : Nat) :
    (x &&& 2 ^ k = 0) ↔ ((x / 2 ^ k) &&& 1 = 0) := by
  constructor
  · intro h
    have hbit := congrArg (fun n => n.testBit k) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at hbit
    have hmod : (x / 2 ^ k) % 2 = 0 := by
      rw [Nat.testBit] at hbit
      simp only [Nat.shiftRight_eq_div_pow, bne_eq_false_iff_eq] at hbit
      rw [Nat.and_comm, Nat.and_one_is_mod] at hbit
      exact hbit
    simpa [Nat.and_one_is_mod] using hmod
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : k = i
    · subst hik
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.and_comm, h]; decide
    · simp [hik]

theorem bitTest_bne_iff (x k : Nat) :
    (if x &&& 2 ^ k = 0 then 0 else 1) = boolNat (((x / 2 ^ k) &&& 1) != 0) := by
  by_cases h : x &&& 2 ^ k = 0
  · have h2 := (bitTest_eq_div_and x k).mp h
    simp [h, h2, boolNat]
  · have h2 : (x / 2 ^ k) &&& 1 ≠ 0 := fun hc => h ((bitTest_eq_div_and x k).mpr hc)
    rw [Nat.and_one_is_mod] at h2
    have h1 : (x / 2 ^ k) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
    simp [h, h1, boolNat]

theorem bit0_bne_iff (x : Nat) :
    (if x &&& 1 = 0 then 0 else 1) = boolNat ((x &&& 1) != 0) := by
  simpa using bitTest_bne_iff x 0

theorem parity8_cpop_eq (x : Nat) :
    (if ((BitVec.ofNat 64 (x &&& 255)).cpop.toNat &&& 1) = 0 then 1 else 0) =
      boolNat (Vex.parity8 (x % 256)) := by
  have hand : x &&& 255 = x % 256 := by
    have := Nat.and_two_pow_sub_one_eq_mod x 8
    simpa using this
  rw [hand, cpop_ofNat_small 8 (x % 256) (by decide) (Nat.mod_lt x (by decide))]
  simp [Vex.parity8, boolNat]

theorem shrq_of_sless (d1 d2 : Nat) (hd1 : d1 < Vex.bitMod 64) (hd2 : d2 < Vex.bitMod 64) :
    (if (if (BitVec.ofNat 64 d1).toInt < (BitVec.ofNat 64 0).toInt then 1 else 0) =
        (if (BitVec.ofNat 64 d2).toInt < (BitVec.ofNat 64 0).toInt then 1 else 0)
     then 0 else 1) =
    boolNat ((((d1 ^^^ d2) / Vex.bitMod 63) &&& 1) != 0) := by
  have h0 : (BitVec.ofNat 64 0).toInt = 0 := rfl
  rw [h0]
  unfold Vex.bitMod
  rw [shrq_of_iff d1 d2 hd1 hd2]
  by_cases h1 : (BitVec.ofNat 64 d1).toInt < 0 <;> by_cases h2 : (BitVec.ofNat 64 d2).toInt < 0 <;>
    simp [h1, h2, boolNat]

theorem bitsToBytes_ok {w bytes : Nat} (h : bitsToBytes w = .ok bytes) :
    (w = 1 ∧ bytes = 1) ∨ (w = 8 ∧ bytes = 1) ∨ (w = 32 ∧ bytes = 4) ∨ (w = 64 ∧ bytes = 8) := by
  unfold bitsToBytes at h
  split at h
  · cases h; exact Or.inl ⟨rfl, rfl⟩
  · cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · cases h; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · cases h

theorem bitsToBytes_valid {w bytes : Nat} (h : bitsToBytes w = .ok bytes) :
    (bytes = 1 ∨ bytes = 4 ∨ bytes = 8) ∧ Vex.bitMod w ≤ modulus bytes := by
  rcases bitsToBytes_ok h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨by omega, by decide⟩

/-! ## `ScratchExtends` and `VexEmitLRel` invariant -/

/-- A pure scratch extension only adds unique temps at offsets `≥ bound` and preserves registers. -/
structure ScratchExt (bound bound' : Nat) (sc sc' : Scratch) : Prop where
  le : bound ≤ bound'
  mod8 : bound' % 8 = 0
  regsEq : sc'.regs = sc.regs
  tempsBound : ∀ off n v, (off, n, v) ∈ sc'.temps → off < bound'
  readOld : ∀ vn, (∀ off n, vn = .u off n → off < bound) → sc'.read vn = sc.read vn

theorem ScratchExt.refl {b : Nat} (hb : b % 8 = 0) {sc : Scratch}
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < b) : ScratchExt b b sc sc :=
  ⟨Nat.le_refl _, hb, rfl, htb, fun _ _ => rfl⟩

theorem ScratchExt.trans {b1 b2 b3 : Nat} {s1 s2 s3 : Scratch}
    (h12 : ScratchExt b1 b2 s1 s2) (h23 : ScratchExt b2 b3 s2 s3) :
    ScratchExt b1 b3 s1 s3 :=
  ⟨Nat.le_trans h12.le h23.le, h23.mod8, h23.regsEq.trans h12.regsEq, h23.tempsBound,
    fun vn hvn => (h23.readOld vn (fun off n heq => Nat.lt_of_lt_of_le (hvn off n heq) h12.le)).trans
      (h12.readOld vn hvn)⟩

theorem scratchExt_alloc {b : Nat} (hb : b % 8 = 0) {sc : Scratch}
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < b) (n v : Nat) :
    ScratchExt b (b + 8) sc { sc with temps := (b, n, v) :: sc.temps } := by
  refine ⟨by omega, by omega, rfl, ?_, ?_⟩
  · intro off n' v' hm
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq; omega
    · have := htb off n' v' htl; omega
  · intro vn hvn
    cases vn with
    | u off sz =>
      have hlt : off < b := hvn off sz rfl
      exact scratch_read_u_ne (by omega)
    | RDI | RAX | EAX | CF | OF | SF | PF | ZF | k _ _ | RSP | RIP => rfl

/-- Simulation invariant coupling VEX `(g, env)` and Ghidra `(e, sc)` during `lowerStmtsL`. -/
structure VexEmitLRel (e : EmitL) (g : Vex.Guest) (env : Vex.TempEnv) (sc : Scratch) : Prop where
  nextU_mod : e.nextU % 8 = 0
  tempsBound : ∀ off n v, (off, n, v) ∈ sc.temps → off < e.nextU
  rdi_eq : sc.regs.rdi = g.rdi
  rax_eq : sc.regs.rax = g.rax
  rdi_lt : g.rdi < Vex.bitMod 64
  rax_lt : g.rax < Vex.bitMod 64
  cf_lt : sc.regs.cf < 2
  of_lt : sc.regs.of_ < 2
  sf_lt : sc.regs.sf < 2
  pf_lt : sc.regs.pf < 2
  zf_lt : sc.regs.zf < 2
  ccBounds : CCBounds g
  pendingRel :
    match e.pending.op, e.pending.dep1, e.pending.dep2 with
    | none, none, none =>
      Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 = .ok
        ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩
    | some opC, none, none =>
      g.ccOp = opC ∧ (opC = Vex.ccOpCopy ∨ opC = Vex.ccOpShrQ)
    | some opC, some off1, none =>
      g.ccOp = opC ∧ opC = Vex.ccOpShrQ ∧ off1 < e.nextU ∧
      sc.read (.u off1 8) = .ok g.ccDep1 ∧ g.ccDep1 < Vex.bitMod 64
    | _, _, _ => False
  tmpsRel : ∀ id,
    match e.tmps.find? (·.1 == id) with
    | none => (env.find? (·.1 == id)).isSome = false
    | some (_, .val w off bound) =>
      ∃ v bytes, bitsToBytes w = .ok bytes ∧ Vex.lookupTemp env id = .ok (w, v) ∧
        v < Vex.bitMod w ∧ (∀ k, bound = some k → v < k) ∧ off < e.nextU ∧ sc.read (.u off bytes) = .ok v
    | some (_, .ccOpReg) => e.pending.isEmpty = true ∧ Vex.lookupTemp env id = .ok (64, g.ccOp)
    | some (_, .ccDep1Reg) => e.pending.isEmpty = true ∧ Vex.lookupTemp env id = .ok (64, g.ccDep1)
    | some (_, .ccDep2Reg) => e.pending.isEmpty = true ∧ Vex.lookupTemp env id = .ok (64, g.ccDep2)
    | some (_, .ccNdepReg) => ∃ v, Vex.lookupTemp env id = .ok (64, v)
    | some (_, .staleCCReg) => ∃ w v, Vex.lookupTemp env id = .ok (w, v)

theorem VexEmitLRel.extend {e e' : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc sc' : Scratch}
    (h : VexEmitLRel e g env sc)
    (hext : ScratchExt e.nextU e'.nextU sc sc')
    (htmps : e'.tmps = e.tmps) (hpend : e'.pending = e.pending) :
    VexEmitLRel e' g env sc' := by
  refine ⟨hext.mod8, hext.tempsBound, hext.regsEq ▸ h.rdi_eq, hext.regsEq ▸ h.rax_eq,
    h.rdi_lt, h.rax_lt, hext.regsEq ▸ h.cf_lt, hext.regsEq ▸ h.of_lt, hext.regsEq ▸ h.sf_lt,
    hext.regsEq ▸ h.pf_lt, hext.regsEq ▸ h.zf_lt, h.ccBounds, ?_, ?_⟩
  · rw [hpend]
    have hp := h.pendingRel
    cases ho : e.pending.op with
    | none =>
      cases hd1 : e.pending.dep1 with
      | none =>
        cases hd2 : e.pending.dep2 with
        | none => simp only [ho, hd1, hd2] at hp ⊢; simpa [hext.regsEq] using hp
        | some _ => simp [ho, hd1, hd2] at hp
      | some _ => simp [ho, hd1] at hp
    | some opC =>
      cases hd1 : e.pending.dep1 with
      | none =>
        cases hd2 : e.pending.dep2 with
        | none => simp only [ho, hd1, hd2] at hp ⊢; exact hp
        | some _ => simp [ho, hd1, hd2] at hp
      | some off1 =>
        cases hd2 : e.pending.dep2 with
        | none =>
          simp only [ho, hd1, hd2] at hp ⊢
          obtain ⟨h1, h2, h3, h4, h5⟩ := hp
          exact ⟨h1, h2, Nat.lt_of_lt_of_le h3 hext.le, (hext.readOld _ (fun _ _ heq => by cases heq; exact h3)).trans h4, h5⟩
        | some _ => simp [ho, hd1, hd2] at hp
  · intro id
    rw [htmps, hpend]
    have ht := h.tmpsRel id
    cases hf : e.tmps.find? (·.1 == id) with
    | none => simp only [hf] at ht ⊢; exact ht
    | some p =>
      rcases p with ⟨k, tb⟩
      simp only [hf] at ht ⊢
      cases tb with
      | val w off bound =>
        obtain ⟨v, bytes, hbb, hlu, hlt, hbd, hoff, hrd⟩ := ht
        exact ⟨v, bytes, hbb, hlu, hlt, hbd, Nat.lt_of_lt_of_le hoff hext.le,
          (hext.readOld _ (fun _ _ heq => by cases heq; exact hoff)).trans hrd⟩
      | ccOpReg | ccDep1Reg | ccDep2Reg | ccNdepReg | staleCCReg => exact ht

/-! ## Combinator simulation lemmas for `EmitL` -/

/-- Every `Varnode` produced by `lowerExprL` has size `bytes` and any `.u off` has `off < e.nextU`. -/
@[expose] def VnBound (bound : Nat) (vn : Varnode) : Prop :=
  ∀ off n, vn = .u off n → off < bound

theorem vnBound_mono {b1 b2 : Nat} {vn : Varnode} (hle : b1 ≤ b2) (h : VnBound b1 vn) :
    VnBound b2 vn := fun off n heq => Nat.lt_of_lt_of_le (h off n heq) hle

private theorem read_preserve_of_regs_eq {s1 s2 : Scratch} {vn : Varnode} {bound : Nat}
    (hregs : s2.regs = s1.regs)
    (hu : ∀ off n, off < bound → s2.read (.u off n) = s1.read (.u off n))
    (hb : VnBound bound vn) : s2.read vn = s1.read vn := by
  cases vn with
  | u off n => exact hu off n (hb off n rfl)
  | RDI | RAX | EAX | CF | OF | SF | PF | ZF | k _ _ | RSP | RIP => simp [Scratch.read, hregs]

private theorem read_preserve_of_flags {s1 s2 : Scratch} {vn : Varnode} {bound : Nat}
    (hrdi : s2.regs.rdi = s1.regs.rdi) (hrax : s2.regs.rax = s1.regs.rax)
    (hsz8 : vn.size = 8)
    (hu : ∀ off n, off < bound → s2.read (.u off n) = s1.read (.u off n))
    (hb : VnBound bound vn) : s2.read vn = s1.read vn := by
  cases vn with
  | u off n => exact hu off n (hb off n rfl)
  | RDI => simp [Scratch.read, hrdi]
  | RAX => simp [Scratch.read, hrax]
  | k _ _ | RSP | RIP => rfl
  | EAX | CF | OF | SF | PF | ZF => cases hsz8

private theorem boolNat_beq1' {x : Nat} (hx : x < 2) : boolNat (x == 1) = x := by
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl <;> rfl

theorem emitXor_sim {e : EmitL} {bytes : Nat} {a b : Varnode} {sc : Scratch} {va vb : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < e.nextU)
    (hby : bytes = 1 ∨ bytes = 4 ∨ bytes = 8)
    (ha_sz : a.size = bytes) (hb_sz : b.size = bytes)
    (ha_b : VnBound e.nextU a) (hb_b : VnBound e.nextU b)
    (ha : sc.read a = .ok va) (hb : sc.read b = .ok vb)
    (hva : va < modulus bytes) (hvb : vb < modulus bytes) :
    ∃ sc' ops,
      (e.emitXor bytes a b).2.ops = e.ops ++ ops ∧
      (e.emitXor bytes a b).2.tmps = e.tmps ∧
      (e.emitXor bytes a b).2.pending = e.pending ∧
      runPureOps ops sc = .ok sc' ∧
      ScratchExt e.nextU (e.emitXor bytes a b).2.nextU sc sc' ∧
      (e.emitXor bytes a b).1.size = bytes ∧
      VnBound (e.emitXor bytes a b).2.nextU (e.emitXor bytes a b).1 ∧
      sc'.read (e.emitXor bytes a b).1 = .ok (va ^^^ vb) := by
  unfold EmitL.emitXor
  let sc1 : Scratch := { sc with temps := (e.nextU, bytes, va ||| vb) :: sc.temps }
  let sc2 : Scratch := { sc1 with temps := (e.nextU + 8, bytes, va &&& vb) :: sc1.temps }
  let sc3 : Scratch := { sc2 with temps := (e.nextU + 16, bytes, ((va ||| vb) + modulus bytes - (va &&& vb)) % modulus bytes) :: sc2.temps }
  have he1 := scratchExt_alloc hmod htb bytes (va ||| vb)
  have he2 := scratchExt_alloc (b := e.nextU + 8) (by omega) he1.tempsBound bytes (va &&& vb)
  have he3 := scratchExt_alloc (b := e.nextU + 16) (by omega) he2.tempsBound bytes (((va ||| vb) + modulus bytes - (va &&& vb)) % modulus bytes)
  have h1 : sc1.read a = .ok va := (he1.readOld a ha_b).trans ha
  have h2 : sc1.read b = .ok vb := (he1.readOld b hb_b).trans hb
  have hrun : runPureOps [
      .binary .INT_OR (.u e.nextU bytes) a b,
      .binary .INT_AND (.u (e.nextU + 8) bytes) a b,
      .binary .INT_SUB (.u (e.nextU + 16) bytes) (.u e.nextU bytes) (.u (e.nextU + 8) bytes)] sc = .ok sc3 := by
    rw [runPureOps_binary .INT_OR (va ||| vb) ha hb (scratch_write_u hmod hby)
      (by rw [ha_sz, hb_sz]; simp [Binary.widths, Varnode.size]) rfl]
    rw [runPureOps_binary .INT_AND (va &&& vb) h1 h2 (scratch_write_u (by omega) hby)
      (by rw [ha_sz, hb_sz]; simp [Binary.widths, Varnode.size]) rfl]
    rw [runPureOps_binary .INT_SUB (((va ||| vb) + modulus bytes - (va &&& vb)) % modulus bytes)
      (by rw [scratch_read_u_ne (by omega)]; exact scratch_read_u_eq)
      scratch_read_u_eq (scratch_write_u (by omega) hby) (by simp [Binary.widths, Varnode.size]) rfl]
    rfl
  have hxor : ((va ||| vb) + modulus bytes - (va &&& vb)) % modulus bytes = va ^^^ vb :=
    xor_eq_or_sub_and_mod va vb (8 * bytes) hva hvb
  refine ⟨sc3, _, rfl, rfl, rfl, hrun,
    by simpa [EmitL.freshU, EmitL.addOps, Nat.add_assoc] using he1.trans (he2.trans he3),
    rfl, fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOps]; omega, ?_⟩
  change sc3.read (.u (e.nextU + 16) bytes) = .ok (va ^^^ vb)
  rw [← hxor]; exact scratch_read_u_eq

theorem emitLtU_sim {e : EmitL} {bytes : Nat} {a b : Varnode} {sc : Scratch} {va vb : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < e.nextU)
    (hby : bytes = 1 ∨ bytes = 4 ∨ bytes = 8)
    (ha_sz : a.size = bytes) (hb_sz : b.size = bytes)
    (_ha_b : VnBound e.nextU a) (hb_b : VnBound e.nextU b)
    (ha : sc.read a = .ok va) (hb : sc.read b = .ok vb)
    (hva : va < modulus bytes) (hvb : vb < modulus bytes) :
    ∃ sc' ops,
      (e.emitLtU bytes a b).2.ops = e.ops ++ ops ∧
      (e.emitLtU bytes a b).2.tmps = e.tmps ∧
      (e.emitLtU bytes a b).2.pending = e.pending ∧
      runPureOps ops sc = .ok sc' ∧
      ScratchExt e.nextU (e.emitLtU bytes a b).2.nextU sc sc' ∧
      (e.emitLtU bytes a b).1.size = 1 ∧
      VnBound (e.emitLtU bytes a b).2.nextU (e.emitLtU bytes a b).1 ∧
      sc'.read (e.emitLtU bytes a b).1 = .ok (if va < vb then 1 else 0) := by
  unfold EmitL.emitLtU
  let maxV := modulus bytes - 1
  have hmaxLt : maxV < modulus bytes := by
    dsimp only [maxV, modulus]; have := Nat.two_pow_pos (8 * bytes); omega
  have hsubEq : (maxV + modulus bytes - va) % modulus bytes = maxV - va := by
    have : maxV + modulus bytes - va = (maxV - va) + modulus bytes := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let sc1 : Scratch := { sc with temps := (e.nextU, bytes, maxV - va) :: sc.temps }
  let sc2 : Scratch := { sc1 with temps := (e.nextU + 8, 1, if modulus bytes ≤ vb + (maxV - va) then 1 else 0) :: sc1.temps }
  have he1 := scratchExt_alloc hmod htb bytes (maxV - va)
  have he2 := scratchExt_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 1 (if modulus bytes ≤ vb + (maxV - va) then 1 else 0)
  have hb1 : sc1.read b = .ok vb := (he1.readOld b hb_b).trans hb
  have hrun : runPureOps [
      .binary .INT_SUB (.u e.nextU bytes) (.k bytes maxV) a,
      .binary .INT_CARRY (.u (e.nextU + 8) 1) b (.u e.nextU bytes)] sc = .ok sc2 := by
    rw [runPureOps_binary .INT_SUB (maxV - va) (scratch_read_k hby hmaxLt) ha (scratch_write_u hmod hby)
      (by rw [ha_sz]; simp [Binary.widths, Varnode.size]) (by simp [Binary.eval, Varnode.size, hsubEq])]
    rw [runPureOps_binary .INT_CARRY (if modulus bytes ≤ vb + (maxV - va) then 1 else 0) hb1 scratch_read_u_eq
      (scratch_write_u (by omega) (Or.inl rfl))
      (by rw [hb_sz]; simp [Binary.widths, Varnode.size]) (by rw [hb_sz]; rfl)]
    rfl
  have hiff := ltU_iff_carry (8 * bytes) va vb hva
  have hresEq : (if modulus bytes ≤ vb + (maxV - va) then 1 else 0) = if va < vb then 1 else 0 := by
    by_cases hlt : va < vb
    · simp [hlt, hiff.mpr hlt, maxV, modulus]
    · simp [hlt, show ¬(modulus bytes ≤ vb + (maxV - va)) from fun hc => hlt (hiff.mp hc)]
  refine ⟨sc2, _, rfl, rfl, rfl, hrun,
    by simpa [EmitL.freshU, EmitL.addOps, Nat.add_assoc] using he1.trans he2,
    rfl, fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOps]; omega, ?_⟩
  change sc2.read (.u (e.nextU + 8) 1) = .ok (if va < vb then 1 else 0)
  rw [← hresEq]; exact scratch_read_u_eq

theorem emitTrunc64to32_sim {e : EmitL} {src : Varnode} {sc : Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8) (hb : VnBound e.nextU src)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitTrunc64to32 src).2.ops = e.ops ++ ops ∧
      (e.emitTrunc64to32 src).2.tmps = e.tmps ∧
      (e.emitTrunc64to32 src).2.pending = e.pending ∧
      runPureOps ops sc = .ok sc' ∧
      ScratchExt e.nextU (e.emitTrunc64to32 src).2.nextU sc sc' ∧
      (e.emitTrunc64to32 src).1.size = 4 ∧
      VnBound (e.emitTrunc64to32 src).2.nextU (e.emitTrunc64to32 src).1 ∧
      sc'.read (e.emitTrunc64to32 src).1 = .ok (v % Vex.bitMod 32) := by
  unfold EmitL.emitTrunc64to32
  let sc1 : Scratch := { sc with temps := (e.nextU, 8, sc.regs.rax) :: sc.temps }
  let sc2 : Scratch := { sc1 with regs.rax := v }
  let sc3 : Scratch := { sc2 with temps := (e.nextU + 8, 4, v % modulus 4) :: sc2.temps }
  let sc4 : Scratch := { sc3 with regs.rax := sc.regs.rax }
  have he1 := scratchExt_alloc hmod htb 8 sc.regs.rax
  have hsrc1 : sc1.read src = .ok v := (he1.readOld src hb).trans hr
  have hsave3 : sc3.read (.u e.nextU 8) = .ok sc.regs.rax := by
    change ({ sc2 with temps := (e.nextU + 8, 4, v % modulus 4) :: sc1.temps } : Scratch).read (.u e.nextU 8) = _
    rw [scratch_read_u_ne (by omega)]
    exact scratch_read_u_eq
  have hrun : runPureOps [
      .unary .COPY (.u e.nextU 8) .RAX,
      .unary .COPY .RAX src,
      .unary .COPY (.u (e.nextU + 8) 4) .EAX,
      .unary .COPY .RAX (.u e.nextU 8)] sc = .ok sc4 := by
    rw [runPureOps_unary .COPY sc.regs.rax (by rfl) (scratch_write_u hmod (Or.inr (Or.inr rfl))) (by rfl) rfl]
    rw [runPureOps_unary .COPY v (dst := .RAX) hsrc1 rfl (by rw [hsz]; rfl) rfl]
    rw [runPureOps_unary .COPY (v % modulus 4) (by rfl) (scratch_write_u (by omega) (Or.inr (Or.inl rfl))) (by rfl) rfl]
    rw [runPureOps_unary .COPY sc.regs.rax (dst := .RAX) hsave3 rfl (by rfl) rfl]
    rfl
  have hext : ScratchExt e.nextU (e.nextU + 8 + 8) sc sc4 := by
    have hregs4 : sc4.regs = sc.regs := by cases sc with | mk r t => cases r; rfl
    have he2 := scratchExt_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 4 (v % modulus 4)
    refine ⟨by omega, by omega, hregs4, he2.tempsBound, ?_⟩
    intro vn hvn
    cases vn with
    | u off sz =>
      have hlt : off < e.nextU := hvn off sz rfl
      change ({ regs := sc.regs, temps := (e.nextU + 8, 4, v % modulus 4) :: sc1.temps } : Scratch).read (.u off sz) = _
      rw [scratch_read_u_ne_regs sc.regs sc1.regs (by omega)]
      exact he1.readOld (.u off sz) hvn
    | RDI | RAX | EAX | CF | OF | SF | PF | ZF | k _ _ | RSP | RIP =>
      simp [Scratch.read, hregs4]
  refine ⟨sc4, _, rfl, rfl, rfl, hrun, hext, rfl, fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOps]; omega, ?_⟩
  exact scratch_read_u_eq

theorem emitTrunc64to8_sim {e : EmitL} {src : Varnode} {sc : Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8) (hb : VnBound e.nextU src)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitTrunc64to8 src).2.ops = e.ops ++ ops ∧
      (e.emitTrunc64to8 src).2.tmps = e.tmps ∧
      (e.emitTrunc64to8 src).2.pending = e.pending ∧
      runPureOps ops sc = .ok sc' ∧
      ScratchExt e.nextU (e.emitTrunc64to8 src).2.nextU sc sc' ∧
      (e.emitTrunc64to8 src).1.size = 1 ∧
      VnBound (e.emitTrunc64to8 src).2.nextU (e.emitTrunc64to8 src).1 ∧
      sc'.read (e.emitTrunc64to8 src).1 = .ok (v % 256) := by
  unfold EmitL.emitTrunc64to8
  -- One-bit step lemma
  have hstep : ∀ (acc : Varnode × EmitL) (bit : Nat) (sA : Scratch) (curVal : Nat),
      bit < 8 →
      acc.2.nextU % 8 = 0 →
      (∀ off n w, (off, n, w) ∈ sA.temps → off < acc.2.nextU) →
      acc.1.size = 1 →
      VnBound acc.2.nextU acc.1 →
      VnBound acc.2.nextU src →
      sA.read acc.1 = .ok curVal →
      sA.read src = .ok v →
      let p := 2 ^ bit
      let stepFn := fun (a : Varnode × EmitL) (b : Nat) =>
        let (cur, em) := a
        let pw := 2 ^ b
        let (uMask, em) := em.freshU 8
        let (uBit, em) := em.freshU 1
        let (uTerm, em) := em.freshU 1
        let (uNext, em) := em.freshU 1
        let em := em.addOps [
          .binary .INT_AND uMask src (.k 8 pw),
          .binary .INT_NOTEQUAL uBit uMask (.k 8 0),
          .binary .INT_MULT uTerm uBit (.k 1 pw),
          .binary .INT_OR uNext cur uTerm
        ]
        (uNext, em)
      let res := stepFn acc bit
      ∃ sB opsB,
        res.2.ops = acc.2.ops ++ opsB ∧
        res.2.tmps = acc.2.tmps ∧
        res.2.pending = acc.2.pending ∧
        runPureOps opsB sA = .ok sB ∧
        ScratchExt acc.2.nextU res.2.nextU sA sB ∧
        res.1.size = 1 ∧
        VnBound res.2.nextU res.1 ∧
        sB.read res.1 = .ok (curVal ||| ((if (v &&& p) = 0 then 0 else 1) * p % 256)) := by
    intro acc bit sA curVal hbit hmA htbA hszA hbA hbSrc hrA hrSrc
    rcases acc with ⟨cur, em⟩
    dsimp only at hmA htbA hszA hbA hbSrc hrA hrSrc ⊢
    dsimp only [EmitL.freshU, EmitL.addOps]
    have hp8 : 2 ^ bit < modulus 8 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hp1 : 2 ^ bit < modulus 1 := Nat.pow_lt_pow_right (by decide) (by omega)
    let vMask := v &&& 2 ^ bit
    let vBit := if vMask = 0 then 0 else 1
    let vTerm := (vBit * 2 ^ bit) % 256
    let vNext := curVal ||| vTerm
    let s1 : Scratch := { sA with temps := (em.nextU, 8, vMask) :: sA.temps }
    let s2 : Scratch := { s1 with temps := (em.nextU + 8, 1, vBit) :: s1.temps }
    let s3 : Scratch := { s2 with temps := (em.nextU + 16, 1, vTerm) :: s2.temps }
    let s4 : Scratch := { s3 with temps := (em.nextU + 24, 1, vNext) :: s3.temps }
    have he1 := scratchExt_alloc hmA htbA 8 vMask
    have he2 := scratchExt_alloc (b := em.nextU + 8) (by omega) he1.tempsBound 1 vBit
    have he3 := scratchExt_alloc (b := em.nextU + 16) (by omega) he2.tempsBound 1 vTerm
    have he4 := scratchExt_alloc (b := em.nextU + 24) (by omega) he3.tempsBound 1 vNext
    have hcur3 : s3.read cur = .ok curVal := ((he1.trans (he2.trans he3)).readOld cur hbA).trans hrA
    have hrun : runPureOps [
        .binary .INT_AND (.u em.nextU 8) src (.k 8 (2 ^ bit)),
        .binary .INT_NOTEQUAL (.u (em.nextU + 8) 1) (.u em.nextU 8) (.k 8 0),
        .binary .INT_MULT (.u (em.nextU + 16) 1) (.u (em.nextU + 8) 1) (.k 1 (2 ^ bit)),
        .binary .INT_OR (.u (em.nextU + 24) 1) cur (.u (em.nextU + 16) 1)] sA = .ok s4 := by
      rw [runPureOps_binary .INT_AND vMask hrSrc (scratch_read_k (Or.inr (Or.inr rfl)) hp8)
        (scratch_write_u hmA (Or.inr (Or.inr rfl))) (by rw [hsz]; rfl) rfl]
      rw [runPureOps_binary .INT_NOTEQUAL vBit scratch_read_u_eq (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
        (scratch_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
      rw [runPureOps_binary .INT_MULT vTerm scratch_read_u_eq (scratch_read_k (Or.inl rfl) hp1)
        (scratch_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
      rw [runPureOps_binary .INT_OR vNext hcur3 scratch_read_u_eq (scratch_write_u (by omega) (Or.inl rfl))
        (by rw [hszA]; rfl) rfl]
      rfl
    refine ⟨s4, _, rfl, rfl, rfl, hrun, by simpa [Nat.add_assoc] using he1.trans (he2.trans (he3.trans he4)),
      rfl, fun off _ heq => by cases heq; omega, scratch_read_u_eq⟩
  -- Initial u0 := 0
  let sc0 : Scratch := { sc with temps := (e.nextU, 1, 0) :: sc.temps }
  have he0 := scratchExt_alloc hmod htb 1 0
  have hrun0 : runPureOps [.unary .COPY (.u e.nextU 1) (.k 1 0)] sc = .ok sc0 := by
    rw [runPureOps_unary .COPY 0 (scratch_read_k (Or.inl rfl) (by decide)) (scratch_write_u hmod (Or.inl rfl)) (by rfl) rfl]
    rfl
  -- Fold over bits 0..7
  have hfold : ∀ (bs : List Nat) (acc : Varnode × EmitL) (sA : Scratch) (curVal : Nat),
      (∀ b ∈ bs, b < 8) →
      acc.2.nextU % 8 = 0 →
      (∀ off n w, (off, n, w) ∈ sA.temps → off < acc.2.nextU) →
      acc.1.size = 1 →
      VnBound acc.2.nextU acc.1 →
      VnBound acc.2.nextU src →
      sA.read acc.1 = .ok curVal →
      sA.read src = .ok v →
      let stepFn := fun (a : Varnode × EmitL) (b : Nat) =>
        let (cur, em) := a
        let pw := 2 ^ b
        let (uMask, em) := em.freshU 8
        let (uBit, em) := em.freshU 1
        let (uTerm, em) := em.freshU 1
        let (uNext, em) := em.freshU 1
        let em := em.addOps [
          .binary .INT_AND uMask src (.k 8 pw),
          .binary .INT_NOTEQUAL uBit uMask (.k 8 0),
          .binary .INT_MULT uTerm uBit (.k 1 pw),
          .binary .INT_OR uNext cur uTerm
        ]
        (uNext, em)
      let res := bs.foldl stepFn acc
      ∃ sB opsB,
        res.2.ops = acc.2.ops ++ opsB ∧
        res.2.tmps = acc.2.tmps ∧
        res.2.pending = acc.2.pending ∧
        runPureOps opsB sA = .ok sB ∧
        ScratchExt acc.2.nextU res.2.nextU sA sB ∧
        res.1.size = 1 ∧
        VnBound res.2.nextU res.1 ∧
        sB.read res.1 = .ok (bs.foldl (fun c b => c ||| ((if (v &&& 2 ^ b) = 0 then 0 else 1) * 2 ^ b % 256)) curVal) := by
    intro bs
    induction bs with
    | nil =>
      intro acc sA curVal _ hmA htbA hszA hbA _ hrA _
      exact ⟨sA, [], by simp, rfl, rfl, rfl, ScratchExt.refl hmA htbA, hszA, hbA, hrA⟩
    | cons b rest ih =>
      intro acc sA curVal hlt hmA htbA hszA hbA hbSrc hrA hrSrc
      have hb8 : b < 8 := hlt b (List.mem_cons_self ..)
      have hrest8 : ∀ x ∈ rest, x < 8 := fun x hx => hlt x (List.mem_cons_of_mem b hx)
      obtain ⟨s1, ops1, hops1, htmps1, hpend1, hrun1, hext1, hsz1, hb1, hr1⟩ :=
        hstep acc b sA curVal hb8 hmA htbA hszA hbA hbSrc hrA hrSrc
      obtain ⟨s2, ops2, hops2, htmps2, hpend2, hrun2, hext2, hsz2, hb2, hr2⟩ :=
        ih _ s1 _ hrest8 hext1.mod8 hext1.tempsBound hsz1 hb1 (vnBound_mono hext1.le hbSrc) hr1
          ((hext1.readOld src hbSrc).trans hrSrc)
      refine ⟨s2, ops1 ++ ops2, by simp only [List.foldl_cons]; rw [hops2, hops1, List.append_assoc],
        by simpa only [List.foldl_cons] using htmps2.trans htmps1,
        by simpa only [List.foldl_cons] using hpend2.trans hpend1,
        by rw [runPureOps_append hrun1, hrun2],
        hext1.trans hext2, hsz2, hb2, hr2⟩
  obtain ⟨sF, opsF, hopsF, htmpsF, hpendF, hrunF, hextF, hszF, hbF, hrF⟩ :=
    hfold (List.range 8) (.u e.nextU 1, { e with nextU := e.nextU + 8, ops := e.ops ++ [.unary .COPY (.u e.nextU 1) (.k 1 0)] })
      sc0 0 (fun b hb => by simpa using hb) (show (e.nextU + 8) % 8 = 0 by omega) he0.tempsBound rfl
      (fun off _ heq => by cases heq; show e.nextU < e.nextU + 8; omega) (vnBound_mono he0.le hb) scratch_read_u_eq
      ((he0.readOld src hb).trans hr)
  have hvalEq : (List.range 8).foldl (fun c b => c ||| ((if (v &&& 2 ^ b) = 0 then 0 else 1) * 2 ^ b % 256)) 0 = v % 256 := by
    have he := extractLow8_eq v
    rw [← he]
    unfold extractLow8
    have hstep_eq : ∀ b : Nat, b < 8 →
        ((if (v &&& 2 ^ b) = 0 then 0 else 1) * 2 ^ b % 256) = if (v &&& 2 ^ b) != 0 then 2 ^ b else 0 := by
      intro b hb8
      have hpow : 2 ^ b < 256 := Nat.pow_lt_pow_right (by decide) hb8
      by_cases h : v &&& 2 ^ b = 0
      · simp [h]
      · simp [h, Nat.mod_eq_of_lt hpow]
    simp [List.range_succ, hstep_eq 1 (by decide), hstep_eq 2 (by decide),
      hstep_eq 3 (by decide), hstep_eq 4 (by decide), hstep_eq 5 (by decide),
      hstep_eq 6 (by decide), hstep_eq 7 (by decide)]
  rw [hvalEq] at hrF
  refine ⟨sF, [.unary .COPY (.u e.nextU 1) (.k 1 0)] ++ opsF,
    by simpa [EmitL.freshU, EmitL.addOp, List.append_assoc] using hopsF,
    htmpsF, hpendF, by rw [runPureOps_append hrun0, hrunF], he0.trans hextF, hszF, hbF, hrF⟩

theorem emitIte_sim {e : EmitL} {bytes : Nat} {cV tV fV : Varnode} {sc : Scratch} {vc vt vf : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < e.nextU)
    (hby : bytes = 1 ∨ bytes = 4 ∨ bytes = 8)
    (hc_sz : cV.size = 1) (ht_sz : tV.size = bytes) (hf_sz : fV.size = bytes)
    (hc_b : VnBound e.nextU cV) (ht_b : VnBound e.nextU tV) (hf_b : VnBound e.nextU fV)
    (hc : sc.read cV = .ok vc) (ht : sc.read tV = .ok vt) (hf : sc.read fV = .ok vf)
    (hvc : vc < 2) (hvt : vt < modulus bytes) (hvf : vf < modulus bytes) :
    ∃ sc' ops,
      (e.emitIte bytes cV tV fV).2.ops = e.ops ++ ops ∧
      (e.emitIte bytes cV tV fV).2.tmps = e.tmps ∧
      (e.emitIte bytes cV tV fV).2.pending = e.pending ∧
      runPureOps ops sc = .ok sc' ∧
      ScratchExt e.nextU (e.emitIte bytes cV tV fV).2.nextU sc sc' ∧
      (e.emitIte bytes cV tV fV).1.size = bytes ∧
      VnBound (e.emitIte bytes cV tV fV).2.nextU (e.emitIte bytes cV tV fV).1 ∧
      sc'.read (e.emitIte bytes cV tV fV).1 = .ok (if vc == 1 then vt else vf) := by
  have hmask : ∀ (em : EmitL) (sA : Scratch) (cW : Varnode),
      em.nextU % 8 = 0 →
      (∀ off n w, (off, n, w) ∈ sA.temps → off < em.nextU) →
      cW.size = bytes →
      VnBound em.nextU cW → VnBound em.nextU tV → VnBound em.nextU fV →
      sA.read cW = .ok vc → sA.read tV = .ok vt → sA.read fV = .ok vf →
      ∃ sB,
        let maxVal := modulus bytes - 1
        let opsB : List Op := [
          .binary .INT_SUB (.u em.nextU bytes) (.k bytes 0) cW,
          .binary .INT_SUB (.u (em.nextU + 8) bytes) (.k bytes maxVal) (.u em.nextU bytes),
          .binary .INT_AND (.u (em.nextU + 16) bytes) tV (.u em.nextU bytes),
          .binary .INT_AND (.u (em.nextU + 24) bytes) fV (.u (em.nextU + 8) bytes),
          .binary .INT_OR (.u (em.nextU + 32) bytes) (.u (em.nextU + 16) bytes) (.u (em.nextU + 24) bytes)
        ]
        runPureOps opsB sA = .ok sB ∧
        ScratchExt em.nextU (em.nextU + 8 + 8 + 8 + 8 + 8) sA sB ∧
        sB.read (.u (em.nextU + 32) bytes) = .ok (if vc == 1 then vt else vf) := by
    intro em sA cW hmA htbA hcwSz _ htB hfB hrCW hrT hrF
    let maxV := modulus bytes - 1
    let vMask := (0 + modulus bytes - vc) % modulus bytes
    let vNotMask := (maxV + modulus bytes - vMask) % modulus bytes
    let vT := vt &&& vMask
    let vF := vf &&& vNotMask
    let vRes := vT ||| vF
    let s1 : Scratch := { sA with temps := (em.nextU, bytes, vMask) :: sA.temps }
    let s2 : Scratch := { s1 with temps := (em.nextU + 8, bytes, vNotMask) :: s1.temps }
    let s3 : Scratch := { s2 with temps := (em.nextU + 16, bytes, vT) :: s2.temps }
    let s4 : Scratch := { s3 with temps := (em.nextU + 24, bytes, vF) :: s3.temps }
    let s5 : Scratch := { s4 with temps := (em.nextU + 32, bytes, vRes) :: s4.temps }
    have he1 := scratchExt_alloc hmA htbA bytes vMask
    have he2 := scratchExt_alloc (b := em.nextU + 8) (by omega) he1.tempsBound bytes vNotMask
    have he3 := scratchExt_alloc (b := em.nextU + 16) (by omega) he2.tempsBound bytes vT
    have he4 := scratchExt_alloc (b := em.nextU + 24) (by omega) he3.tempsBound bytes vF
    have he5 := scratchExt_alloc (b := em.nextU + 32) (by omega) he4.tempsBound bytes vRes
    have h0Lt : 0 < modulus bytes := Nat.two_pow_pos (8 * bytes)
    have hmLt : maxV < modulus bytes := by dsimp only [maxV]; omega
    have hrun : runPureOps [
        .binary .INT_SUB (.u em.nextU bytes) (.k bytes 0) cW,
        .binary .INT_SUB (.u (em.nextU + 8) bytes) (.k bytes maxV) (.u em.nextU bytes),
        .binary .INT_AND (.u (em.nextU + 16) bytes) tV (.u em.nextU bytes),
        .binary .INT_AND (.u (em.nextU + 24) bytes) fV (.u (em.nextU + 8) bytes),
        .binary .INT_OR (.u (em.nextU + 32) bytes) (.u (em.nextU + 16) bytes) (.u (em.nextU + 24) bytes)] sA = .ok s5 := by
      rw [runPureOps_binary .INT_SUB vMask (scratch_read_k hby h0Lt) hrCW (scratch_write_u hmA hby)
        (by rw [hcwSz]; simp [Binary.widths, Varnode.size]) rfl]
      rw [runPureOps_binary .INT_SUB vNotMask (scratch_read_k hby hmLt) scratch_read_u_eq
        (scratch_write_u (by omega) hby) (by simp [Binary.widths, Varnode.size]) rfl]
      rw [runPureOps_binary .INT_AND vT ((he1.trans he2).readOld tV htB |>.trans hrT)
        (by rw [scratch_read_u_ne (by omega)]; exact scratch_read_u_eq)
        (scratch_write_u (by omega) hby) (by rw [ht_sz]; simp [Binary.widths, Varnode.size]) rfl]
      rw [runPureOps_binary .INT_AND vF ((he1.trans (he2.trans he3)).readOld fV hfB |>.trans hrF)
        (by rw [scratch_read_u_ne (by omega)]; exact scratch_read_u_eq)
        (scratch_write_u (by omega) hby) (by rw [hf_sz]; simp [Binary.widths, Varnode.size]) rfl]
      rw [runPureOps_binary .INT_OR vRes (by rw [scratch_read_u_ne (by omega)]; exact scratch_read_u_eq)
        scratch_read_u_eq (scratch_write_u (by omega) hby) (by simp [Binary.widths, Varnode.size]) rfl]
      rfl
    have hite : vRes = if vc == 1 then vt else vf := by
      have h01 : vc = 0 ∨ vc = 1 := by omega
      have heq := ite_mask_eq (8 * bytes) vc vt vf hvc hvt hvf
      dsimp only [vRes, vT, vF, vMask, vNotMask, maxV, modulus]
      rcases h01 with rfl | rfl
      · simpa using heq
      · simpa using heq
    refine ⟨s5, hrun, by simpa [Nat.add_assoc] using he1.trans (he2.trans (he3.trans (he4.trans he5))), ?_⟩
    rw [← hite]; exact scratch_read_u_eq
  unfold EmitL.emitIte
  rcases hby with rfl | rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte]
    obtain ⟨sB, hrun, hext, hrd⟩ := hmask e sc cV hmod htb hc_sz hc_b ht_b hf_b hc ht hf
    exact ⟨sB, _, rfl, rfl, rfl, hrun, hext, rfl, fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOps]; omega,
      by simpa [EmitL.freshU, EmitL.addOps, Nat.add_assoc] using hrd⟩
  · simp only [show (4 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    let sc0 : Scratch := { sc with temps := (e.nextU, 4, vc) :: sc.temps }
    have he0 := scratchExt_alloc hmod htb 4 vc
    have hrun0 : runPureOps [.unary .INT_ZEXT (.u e.nextU 4) cV] sc = .ok sc0 := by
      rw [runPureOps_unary .INT_ZEXT vc hc (scratch_write_u hmod (Or.inr (Or.inl rfl)))
        (by rw [hc_sz]; rfl) rfl]
      rfl
    let e0 : EmitL := { e with nextU := e.nextU + 8, ops := e.ops ++ [.unary .INT_ZEXT (.u e.nextU 4) cV] }
    obtain ⟨sB, hrunB, hextB, hrdB⟩ := hmask e0 sc0 (.u e.nextU 4) (by dsimp [e0]; omega) he0.tempsBound rfl
      (fun off _ heq => by cases heq; dsimp [e0]; omega) (vnBound_mono he0.le ht_b) (vnBound_mono he0.le hf_b)
      scratch_read_u_eq ((he0.readOld tV ht_b).trans ht) ((he0.readOld fV hf_b).trans hf)
    refine ⟨sB, [.unary .INT_ZEXT (.u e.nextU 4) cV] ++ [
        .binary .INT_SUB (.u e0.nextU 4) (.k 4 0) (.u e.nextU 4),
        .binary .INT_SUB (.u (e0.nextU + 8) 4) (.k 4 (modulus 4 - 1)) (.u e0.nextU 4),
        .binary .INT_AND (.u (e0.nextU + 16) 4) tV (.u e0.nextU 4),
        .binary .INT_AND (.u (e0.nextU + 24) 4) fV (.u (e0.nextU + 8) 4),
        .binary .INT_OR (.u (e0.nextU + 32) 4) (.u (e0.nextU + 16) 4) (.u (e0.nextU + 24) 4)],
      by simp [e0, EmitL.freshU, EmitL.addOp, EmitL.addOps, List.append_assoc, Nat.add_assoc], rfl, rfl,
      by rw [runPureOps_append hrun0]; exact hrunB, he0.trans hextB, rfl,
      fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOp, EmitL.addOps]; omega,
      by simpa [e0, EmitL.freshU, EmitL.addOp, EmitL.addOps, Nat.add_assoc] using hrdB⟩
  · simp only [show (8 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    let sc0 : Scratch := { sc with temps := (e.nextU, 8, vc) :: sc.temps }
    have he0 := scratchExt_alloc hmod htb 8 vc
    have hrun0 : runPureOps [.unary .INT_ZEXT (.u e.nextU 8) cV] sc = .ok sc0 := by
      rw [runPureOps_unary .INT_ZEXT vc hc (scratch_write_u hmod (Or.inr (Or.inr rfl)))
        (by rw [hc_sz]; rfl) rfl]
      rfl
    let e0 : EmitL := { e with nextU := e.nextU + 8, ops := e.ops ++ [.unary .INT_ZEXT (.u e.nextU 8) cV] }
    obtain ⟨sB, hrunB, hextB, hrdB⟩ := hmask e0 sc0 (.u e.nextU 8) (by dsimp [e0]; omega) he0.tempsBound rfl
      (fun off _ heq => by cases heq; dsimp [e0]; omega) (vnBound_mono he0.le ht_b) (vnBound_mono he0.le hf_b)
      scratch_read_u_eq ((he0.readOld tV ht_b).trans ht) ((he0.readOld fV hf_b).trans hf)
    refine ⟨sB, [.unary .INT_ZEXT (.u e.nextU 8) cV] ++ [
        .binary .INT_SUB (.u e0.nextU 8) (.k 8 0) (.u e.nextU 8),
        .binary .INT_SUB (.u (e0.nextU + 8) 8) (.k 8 (modulus 8 - 1)) (.u e0.nextU 8),
        .binary .INT_AND (.u (e0.nextU + 16) 8) tV (.u e0.nextU 8),
        .binary .INT_AND (.u (e0.nextU + 24) 8) fV (.u (e0.nextU + 8) 8),
        .binary .INT_OR (.u (e0.nextU + 32) 8) (.u (e0.nextU + 16) 8) (.u (e0.nextU + 24) 8)],
      by simp [e0, EmitL.freshU, EmitL.addOp, EmitL.addOps, List.append_assoc, Nat.add_assoc], rfl, rfl,
      by rw [runPureOps_append hrun0]; exact hrunB, he0.trans hextB, rfl,
      fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOp, EmitL.addOps]; omega,
      by simpa [e0, EmitL.freshU, EmitL.addOp, EmitL.addOps, Nat.add_assoc] using hrdB⟩

theorem emitBitTest_u_sim {e : EmitL} {src : Varnode} {bit dstOff : Nat} {sc : Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8) (hbit : bit < 64)
    (hdstMod : dstOff % 8 = 0) (hdstLt : dstOff < e.nextU)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitBitTest src bit (.u dstOff 1)).ops = e.ops ++ ops ∧
      (e.emitBitTest src bit (.u dstOff 1)).tmps = e.tmps ∧
      (e.emitBitTest src bit (.u dstOff 1)).pending = e.pending ∧
      (e.emitBitTest src bit (.u dstOff 1)).nextU = e.nextU + 8 ∧
      runPureOps ops sc = .ok sc' ∧
      sc'.regs = sc.regs ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e.nextU + 8) ∧
      (∀ off n, off < e.nextU → off ≠ dstOff → sc'.read (.u off n) = sc.read (.u off n)) ∧
      sc'.read (.u dstOff 1) = .ok (boolNat (((v / 2 ^ bit) &&& 1) != 0)) := by
  unfold EmitL.emitBitTest
  have hp8 : 2 ^ bit < modulus 8 := Nat.pow_lt_pow_right (by decide) hbit
  let vM := v &&& 2 ^ bit
  let vB := if vM = 0 then 0 else 1
  let sc1 : Scratch := { sc with temps := (e.nextU, 8, vM) :: sc.temps }
  let sc2 : Scratch := { sc1 with temps := (dstOff, 1, vB) :: sc1.temps }
  have hrun : runPureOps [
      .binary .INT_AND (.u e.nextU 8) src (.k 8 (2 ^ bit)),
      .binary .INT_NOTEQUAL (.u dstOff 1) (.u e.nextU 8) (.k 8 0)] sc = .ok sc2 := by
    rw [runPureOps_binary .INT_AND vM hr (scratch_read_k (Or.inr (Or.inr rfl)) hp8)
      (scratch_write_u hmod (Or.inr (Or.inr rfl))) (by rw [hsz]; rfl) rfl]
    rw [runPureOps_binary .INT_NOTEQUAL vB scratch_read_u_eq (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
      (scratch_write_u hdstMod (Or.inl rfl)) (by rfl) rfl]
    rfl
  refine ⟨sc2, _, rfl, rfl, rfl, rfl, hrun, rfl, ?_, ?_, ?_⟩
  · intro off n w hm
    rcases List.mem_cons.mp hm with heq | hm1
    · cases heq; omega
    · rcases List.mem_cons.mp hm1 with heq2 | htl
      · cases heq2; omega
      · have := htb off n w htl; omega
  · intro off n hlt hne
    change ({ sc1 with temps := (dstOff, 1, vB) :: sc1.temps } : Scratch).read (.u off n) = _
    rw [scratch_read_u_ne (Ne.symm hne)]
    exact scratch_read_u_ne (by omega)
  · rw [← bitTest_bne_iff v bit]
    exact scratch_read_u_eq

theorem emitBitTest_flag_sim {e : EmitL} {src dst : Varnode} {bit : Nat} {sc : Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8) (hbit : bit < 64)
    (hdst : dst = .CF ∨ dst = .PF ∨ dst = .ZF ∨ dst = .SF ∨ dst = .OF)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitBitTest src bit dst).ops = e.ops ++ ops ∧
      (e.emitBitTest src bit dst).tmps = e.tmps ∧
      (e.emitBitTest src bit dst).pending = e.pending ∧
      (e.emitBitTest src bit dst).nextU = e.nextU + 8 ∧
      runPureOps ops sc = .ok sc' ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e.nextU + 8) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) ∧
      ({ sc with temps := (e.nextU, 8, v &&& 2 ^ bit) :: sc.temps } : Scratch).write dst
        (boolNat (((v / 2 ^ bit) &&& 1) != 0)) = .ok sc' := by
  unfold EmitL.emitBitTest
  have hp8 : 2 ^ bit < modulus 8 := Nat.pow_lt_pow_right (by decide) hbit
  let vM := v &&& 2 ^ bit
  let vB := boolNat (((v / 2 ^ bit) &&& 1) != 0)
  have hvB : (if vM = 0 then 0 else 1) = vB := bitTest_bne_iff v bit
  rcases hdst with rfl | rfl | rfl | rfl | rfl <;> (
    refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
    · rw [runPureOps_binary .INT_AND vM hr (scratch_read_k (Or.inr (Or.inr rfl)) hp8)
        (scratch_write_u hmod (Or.inr (Or.inr rfl))) (by rw [hsz]; rfl) rfl]
      first
      | (rw [runPureOps_binary .INT_NOTEQUAL vB (dst := .CF) scratch_read_u_eq
          (scratch_read_k (Or.inr (Or.inr rfl)) (by decide)) rfl (by rfl) hvB]; rfl)
      | (rw [runPureOps_binary .INT_NOTEQUAL vB (dst := .PF) scratch_read_u_eq
          (scratch_read_k (Or.inr (Or.inr rfl)) (by decide)) rfl (by rfl) hvB]; rfl)
      | (rw [runPureOps_binary .INT_NOTEQUAL vB (dst := .ZF) scratch_read_u_eq
          (scratch_read_k (Or.inr (Or.inr rfl)) (by decide)) rfl (by rfl) hvB]; rfl)
      | (rw [runPureOps_binary .INT_NOTEQUAL vB (dst := .SF) scratch_read_u_eq
          (scratch_read_k (Or.inr (Or.inr rfl)) (by decide)) rfl (by rfl) hvB]; rfl)
      | (rw [runPureOps_binary .INT_NOTEQUAL vB (dst := .OF) scratch_read_u_eq
          (scratch_read_k (Or.inr (Or.inr rfl)) (by decide)) rfl (by rfl) hvB]; rfl)
    · intro off n w hm
      rcases List.mem_cons.mp hm with heq | htl
      · cases heq; omega
      · have := htb off n w htl; omega
    · intro off n hlt
      exact scratch_read_u_ne (by omega))

theorem emitParity8_u_sim {e : EmitL} {src : Varnode} {dstOff : Nat} {sc : Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8)
    (hdstMod : dstOff % 8 = 0) (hdstLt : dstOff < e.nextU)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitParity8 src (.u dstOff 1)).ops = e.ops ++ ops ∧
      (e.emitParity8 src (.u dstOff 1)).tmps = e.tmps ∧
      (e.emitParity8 src (.u dstOff 1)).pending = e.pending ∧
      (e.emitParity8 src (.u dstOff 1)).nextU = e.nextU + 24 ∧
      runPureOps ops sc = .ok sc' ∧
      sc'.regs = sc.regs ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e.nextU + 24) ∧
      (∀ off n, off < e.nextU → off ≠ dstOff → sc'.read (.u off n) = sc.read (.u off n)) ∧
      sc'.read (.u dstOff 1) = .ok (boolNat (Vex.parity8 (v % 256))) := by
  unfold EmitL.emitParity8
  let vLow := v &&& 255
  let vPop := (BitVec.ofNat 64 vLow).cpop.toNat
  let vBit := vPop &&& 1
  let vPar := if vBit = 0 then 1 else 0
  let s1 : Scratch := { sc with temps := (e.nextU, 8, vLow) :: sc.temps }
  let s2 : Scratch := { s1 with temps := (e.nextU + 8, 1, vPop) :: s1.temps }
  let s3 : Scratch := { s2 with temps := (e.nextU + 16, 1, vBit) :: s2.temps }
  let s4 : Scratch := { s3 with temps := (dstOff, 1, vPar) :: s3.temps }
  have hrun : runPureOps [
      .binary .INT_AND (.u e.nextU 8) src (.k 8 255),
      .unary .POPCOUNT (.u (e.nextU + 8) 1) (.u e.nextU 8),
      .binary .INT_AND (.u (e.nextU + 16) 1) (.u (e.nextU + 8) 1) (.k 1 1),
      .binary .INT_EQUAL (.u dstOff 1) (.u (e.nextU + 16) 1) (.k 1 0)] sc = .ok s4 := by
    rw [runPureOps_binary .INT_AND vLow hr (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
      (scratch_write_u hmod (Or.inr (Or.inr rfl))) (by rw [hsz]; rfl) rfl]
    rw [runPureOps_unary .POPCOUNT vPop scratch_read_u_eq (scratch_write_u (by omega) (Or.inl rfl)) (by rfl)
      (by dsimp only [Unary.eval, Varnode.size, vPop])]
    rw [runPureOps_binary .INT_AND vBit scratch_read_u_eq (scratch_read_k (Or.inl rfl) (by decide))
      (scratch_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOps_binary .INT_EQUAL vPar scratch_read_u_eq (scratch_read_k (Or.inl rfl) (by decide))
      (scratch_write_u hdstMod (Or.inl rfl)) (by rfl) rfl]
    rfl
  refine ⟨s4, _, rfl, rfl, rfl, by change e.nextU + 8 + 8 + 8 = e.nextU + 24; omega, hrun, rfl, ?_, ?_, ?_⟩
  · intro off n w hm
    rcases List.mem_cons.mp hm with h1 | hm1
    · cases h1; omega
    · rcases List.mem_cons.mp hm1 with h2 | hm2
      · cases h2; omega
      · rcases List.mem_cons.mp hm2 with h3 | hm3
        · cases h3; omega
        · rcases List.mem_cons.mp hm3 with h4 | htl
          · cases h4; omega
          · have := htb off n w htl; omega
  · intro off n hlt hne
    change ({ s3 with temps := (dstOff, 1, vPar) :: s3.temps } : Scratch).read (.u off n) = _
    rw [scratch_read_u_ne (Ne.symm hne), scratch_read_u_ne (by omega),
      scratch_read_u_ne (by omega), scratch_read_u_ne (by omega)]
  · rw [← parity8_cpop_eq v]
    exact scratch_read_u_eq

theorem emitParity8_pf_sim {e : EmitL} {src : Varnode} {sc : Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8) (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitParity8 src .PF).ops = e.ops ++ ops ∧
      (e.emitParity8 src .PF).tmps = e.tmps ∧
      (e.emitParity8 src .PF).pending = e.pending ∧
      (e.emitParity8 src .PF).nextU = e.nextU + 24 ∧
      runPureOps ops sc = .ok sc' ∧
      sc'.regs = { sc.regs with pf := boolNat (Vex.parity8 (v % 256)) } ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e.nextU + 24) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) := by
  unfold EmitL.emitParity8
  let vLow := v &&& 255
  let vPop := (BitVec.ofNat 64 vLow).cpop.toNat
  let vBit := vPop &&& 1
  let vPar := boolNat (Vex.parity8 (v % 256))
  have hvPar : (if vBit = 0 then 1 else 0) = vPar := parity8_cpop_eq v
  let s1 : Scratch := { sc with temps := (e.nextU, 8, vLow) :: sc.temps }
  let s2 : Scratch := { s1 with temps := (e.nextU + 8, 1, vPop) :: s1.temps }
  let s3 : Scratch := { s2 with temps := (e.nextU + 16, 1, vBit) :: s2.temps }
  let s4 : Scratch := { s3 with regs.pf := vPar }
  have hrun : runPureOps [
      .binary .INT_AND (.u e.nextU 8) src (.k 8 255),
      .unary .POPCOUNT (.u (e.nextU + 8) 1) (.u e.nextU 8),
      .binary .INT_AND (.u (e.nextU + 16) 1) (.u (e.nextU + 8) 1) (.k 1 1),
      .binary .INT_EQUAL .PF (.u (e.nextU + 16) 1) (.k 1 0)] sc = .ok s4 := by
    rw [runPureOps_binary .INT_AND vLow hr (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
      (scratch_write_u hmod (Or.inr (Or.inr rfl))) (by rw [hsz]; rfl) rfl]
    rw [runPureOps_unary .POPCOUNT vPop scratch_read_u_eq (scratch_write_u (by omega) (Or.inl rfl)) (by rfl)
      (by dsimp only [Unary.eval, Varnode.size, vPop])]
    rw [runPureOps_binary .INT_AND vBit scratch_read_u_eq (scratch_read_k (Or.inl rfl) (by decide))
      (scratch_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOps_binary .INT_EQUAL vPar (dst := .PF) scratch_read_u_eq (scratch_read_k (Or.inl rfl) (by decide))
      rfl (by rfl) hvPar]
    rfl
  refine ⟨s4, _, rfl, rfl, rfl, by change e.nextU + 8 + 8 + 8 = e.nextU + 24; omega, hrun, rfl, ?_, ?_⟩
  · intro off n w hm
    rcases List.mem_cons.mp hm with h1 | hm1
    · cases h1; omega
    · rcases List.mem_cons.mp hm1 with h2 | hm2
      · cases h2; omega
      · rcases List.mem_cons.mp hm2 with h3 | htl
        · cases h3; omega
        · have := htb off n w htl; omega
  · intro off n hlt
    change ({ regs := s4.regs, temps := (e.nextU + 16, 1, vBit) :: s2.temps } : Scratch).read (.u off n) = _
    rw [scratch_read_u_ne_regs s4.regs s2.regs (by omega),
        scratch_read_u_ne_regs s2.regs s1.regs (by omega),
        scratch_read_u_ne_regs s1.regs sc.regs (by omega)]

/-! ## Condition code evaluation (`emitArchCond`, `emitLazyCond`, `commitFlags`) -/

private theorem boolNat_neg (b : Bool) : boolNat b ^^^ 1 = boolNat (!b) := by
  cases b <;> rfl

private theorem boolNat_or (a b : Bool) : (boolNat a ||| boolNat b) = boolNat (a || b) := by
  cases a <;> cases b <;> rfl

private theorem emitPickCond_sim {e : EmitL} {sc : Scratch}
    {fCF fPF fZF fSF fOF : Varnode} {fl : Vex.Flags} {cond : Nat} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz : fCF.size = 1 ∧ fPF.size = 1 ∧ fZF.size = 1 ∧ fSF.size = 1 ∧ fOF.size = 1)
    (hb : VnBound e.nextU fCF ∧ VnBound e.nextU fPF ∧ VnBound e.nextU fZF ∧ VnBound e.nextU fSF ∧ VnBound e.nextU fOF)
    (hr : sc.read fCF = .ok (boolNat fl.cf) ∧ sc.read fPF = .ok (boolNat fl.pf) ∧
          sc.read fZF = .ok (boolNat fl.zf) ∧ sc.read fSF = .ok (boolNat fl.sf) ∧
          sc.read fOF = .ok (boolNat fl.of_))
    (hcd : Vex.evalCondCode cond fl = .ok b) :
    let pick (f : Varnode) (neg : Bool) : Varnode × EmitL :=
      let (u1, e1) :=
        if neg then
          let (u, e') := e.freshU 1
          (u, e'.addOp (.unary .BOOL_NEGATE u f))
        else (f, e)
      let (u8, e2) := e1.freshU 8
      (u8, e2.addOp (.unary .INT_ZEXT u8 u1))
    let res : Except BridgeError (Varnode × EmitL) :=
      if cond == Vex.condO then .ok (pick fOF false)
      else if cond == Vex.condNO then .ok (pick fOF true)
      else if cond == Vex.condB then .ok (pick fCF false)
      else if cond == Vex.condNB then .ok (pick fCF true)
      else if cond == Vex.condZ then .ok (pick fZF false)
      else if cond == Vex.condNZ then .ok (pick fZF true)
      else if cond == Vex.condS then .ok (pick fSF false)
      else if cond == Vex.condNS then .ok (pick fSF true)
      else if cond == Vex.condP then .ok (pick fPF false)
      else if cond == Vex.condNP then .ok (pick fPF true)
      else if cond == Vex.condBE then
        let (uOr, e) := e.freshU 1
        let (u8, e) := e.freshU 8
        let e := e.addOps [.binary .INT_OR uOr fCF fZF, .unary .INT_ZEXT u8 uOr]
        .ok (u8, e)
      else if cond == Vex.condNBE then
        let (uOr, e) := e.freshU 1
        let (uNeg, e) := e.freshU 1
        let (u8, e) := e.freshU 8
        let e := e.addOps [.binary .INT_OR uOr fCF fZF, .unary .BOOL_NEGATE uNeg uOr, .unary .INT_ZEXT u8 uNeg]
        .ok (u8, e)
      else .error (.unsupportedCondCode cond)
    ∀ vn e', res = .ok (vn, e') →
      ∃ sc' ops,
        e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
        runPureOps ops sc = .ok sc' ∧
        ScratchExt e.nextU e'.nextU sc sc' ∧
        vn.size = 8 ∧ VnBound e'.nextU vn ∧
        sc'.read vn = .ok (boolNat b) := by
  intro pick res vn e' hres
  have hpickF : ∀ (f : Varnode) (bf : Bool), f.size = 1 → VnBound e.nextU f → sc.read f = .ok (boolNat bf) →
      ∃ sc' ops, (pick f false).2.ops = e.ops ++ ops ∧ (pick f false).2.tmps = e.tmps ∧
        (pick f false).2.pending = e.pending ∧ runPureOps ops sc = .ok sc' ∧
        ScratchExt e.nextU (pick f false).2.nextU sc sc' ∧
        (pick f false).1.size = 8 ∧ VnBound (pick f false).2.nextU (pick f false).1 ∧
        sc'.read (pick f false).1 = .ok (boolNat bf) := by
    intro f bf hfsz _ hfr
    let s1 : Scratch := { sc with temps := (e.nextU, 8, boolNat bf) :: sc.temps }
    refine ⟨s1, [.unary .INT_ZEXT (.u e.nextU 8) f], rfl, rfl, rfl, ?_,
      scratchExt_alloc hmod htb 8 (boolNat bf), rfl, fun off _ heq => by cases heq; dsimp [pick, EmitL.freshU, EmitL.addOp]; omega, scratch_read_u_eq⟩
    rw [runPureOps_unary .INT_ZEXT (boolNat bf) hfr (scratch_write_u hmod (Or.inr (Or.inr rfl)))
      (by rw [hfsz]; rfl) rfl]
    rfl
  have hpickT : ∀ (f : Varnode) (bf : Bool), f.size = 1 → VnBound e.nextU f → sc.read f = .ok (boolNat bf) →
      ∃ sc' ops, (pick f true).2.ops = e.ops ++ ops ∧ (pick f true).2.tmps = e.tmps ∧
        (pick f true).2.pending = e.pending ∧ runPureOps ops sc = .ok sc' ∧
        ScratchExt e.nextU (pick f true).2.nextU sc sc' ∧
        (pick f true).1.size = 8 ∧ VnBound (pick f true).2.nextU (pick f true).1 ∧
        sc'.read (pick f true).1 = .ok (boolNat (!bf)) := by
    intro f bf hfsz _ hfr
    let s1 : Scratch := { sc with temps := (e.nextU, 1, boolNat (!bf)) :: sc.temps }
    let s2 : Scratch := { s1 with temps := (e.nextU + 8, 8, boolNat (!bf)) :: s1.temps }
    have he1 := scratchExt_alloc hmod htb 1 (boolNat (!bf))
    have he2 := scratchExt_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 8 (boolNat (!bf))
    refine ⟨s2, [.unary .BOOL_NEGATE (.u e.nextU 1) f, .unary .INT_ZEXT (.u (e.nextU + 8) 8) (.u e.nextU 1)],
      by simp [pick, EmitL.freshU, EmitL.addOp, List.append_assoc], rfl, rfl, ?_,
      he1.trans he2, rfl, fun off _ heq => by cases heq; dsimp [pick, EmitL.freshU, EmitL.addOp]; omega, scratch_read_u_eq⟩
    rw [runPureOps_unary .BOOL_NEGATE (boolNat (!bf)) hfr (scratch_write_u hmod (Or.inl rfl))
      (by rw [hfsz]; rfl) (boolNat_neg bf)]
    rw [runPureOps_unary .INT_ZEXT (boolNat (!bf)) (dst := .u (e.nextU + 8) 8) (a := .u e.nextU 1)
      (scratch_read_u_eq (v := boolNat (!bf))) (scratch_write_u (by omega) (Or.inr (Or.inr rfl))) (by rfl) rfl]
    rfl
  unfold Vex.evalCondCode at hcd
  dsimp only [res] at hres
  by_cases h1 : (cond == Vex.condO) = true
  · simp only [h1, ↓reduceIte, Except.ok.injEq] at hcd hres; cases hcd; cases hres
    exact hpickF fOF fl.of_ hsz.2.2.2.2 hb.2.2.2.2 hr.2.2.2.2
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h2 : (cond == Vex.condNO) = true
  · simp only [h2, ↓reduceIte, Except.ok.injEq] at hcd hres; cases hcd; cases hres
    exact hpickT fOF fl.of_ hsz.2.2.2.2 hb.2.2.2.2 hr.2.2.2.2
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h3 : (cond == Vex.condB) = true
  · simp only [h3, ↓reduceIte, Except.ok.injEq] at hcd hres; cases hcd; cases hres
    exact hpickF fCF fl.cf hsz.1 hb.1 hr.1
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h4 : (cond == Vex.condNB) = true
  · simp only [h4, ↓reduceIte, Except.ok.injEq] at hcd hres; cases hcd; cases hres
    exact hpickT fCF fl.cf hsz.1 hb.1 hr.1
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h5 : (cond == Vex.condZ) = true
  · simp only [h5, ↓reduceIte, Except.ok.injEq] at hcd hres; cases hcd; cases hres
    exact hpickF fZF fl.zf hsz.2.2.1 hb.2.2.1 hr.2.2.1
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h6 : (cond == Vex.condNZ) = true
  · simp only [h6, ↓reduceIte, Except.ok.injEq] at hcd hres; cases hcd; cases hres
    exact hpickT fZF fl.zf hsz.2.2.1 hb.2.2.1 hr.2.2.1
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h7 : (cond == Vex.condS) = true
  · simp only [h7, ↓reduceIte, Except.ok.injEq] at hres
    have hbe : (cond == Vex.condBE) = false := by
      have : cond = Vex.condS := by simpa using h7
      subst this; rfl
    have hnbe : (cond == Vex.condNBE) = false := by
      have : cond = Vex.condS := by simpa using h7
      subst this; rfl
    simp only [hbe, hnbe, h7, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hcd
    cases hcd; cases hres
    exact hpickF fSF fl.sf hsz.2.2.2.1 hb.2.2.2.1 hr.2.2.2.1
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h8 : (cond == Vex.condNS) = true
  · simp only [h8, ↓reduceIte, Except.ok.injEq] at hres
    have hbe : (cond == Vex.condBE) = false := by
      have : cond = Vex.condNS := by simpa using h8
      subst this; rfl
    have hnbe : (cond == Vex.condNBE) = false := by
      have : cond = Vex.condNS := by simpa using h8
      subst this; rfl
    simp only [hbe, hnbe, h8, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hcd
    cases hcd; cases hres
    exact hpickT fSF fl.sf hsz.2.2.2.1 hb.2.2.2.1 hr.2.2.2.1
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h9 : (cond == Vex.condP) = true
  · simp only [h9, ↓reduceIte, Except.ok.injEq] at hres
    have hbe : (cond == Vex.condBE) = false := by
      have : cond = Vex.condP := by simpa using h9
      subst this; rfl
    have hnbe : (cond == Vex.condNBE) = false := by
      have : cond = Vex.condP := by simpa using h9
      subst this; rfl
    simp only [hbe, hnbe, h9, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hcd
    cases hcd; cases hres
    exact hpickF fPF fl.pf hsz.2.1 hb.2.1 hr.2.1
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h10 : (cond == Vex.condNP) = true
  · simp only [h10, ↓reduceIte, Except.ok.injEq] at hres
    have hbe : (cond == Vex.condBE) = false := by
      have : cond = Vex.condNP := by simpa using h10
      subst this; rfl
    have hnbe : (cond == Vex.condNBE) = false := by
      have : cond = Vex.condNP := by simpa using h10
      subst this; rfl
    simp only [hbe, hnbe, h10, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hcd
    cases hcd; cases hres
    exact hpickT fPF fl.pf hsz.2.1 hb.2.1 hr.2.1
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h11 : (cond == Vex.condBE) = true
  · simp only [h11, ↓reduceIte, Except.ok.injEq] at hcd hres
    cases hcd; cases hres
    let s1 : Scratch := { sc with temps := (e.nextU, 1, boolNat (fl.cf || fl.zf)) :: sc.temps }
    let s2 : Scratch := { s1 with temps := (e.nextU + 8, 8, boolNat (fl.cf || fl.zf)) :: s1.temps }
    have he1 := scratchExt_alloc hmod htb 1 (boolNat (fl.cf || fl.zf))
    have he2 := scratchExt_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 8 (boolNat (fl.cf || fl.zf))
    refine ⟨s2, _, rfl, rfl, rfl, ?_, he1.trans he2, rfl,
      fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOps]; omega, scratch_read_u_eq⟩
    dsimp only [EmitL.freshU]
    rw [runPureOps_binary .INT_OR (boolNat (fl.cf || fl.zf)) hr.1 hr.2.2.1 (scratch_write_u hmod (Or.inl rfl))
      (by rw [hsz.1, hsz.2.2.1]; rfl) (boolNat_or fl.cf fl.zf)]
    rw [runPureOps_unary .INT_ZEXT (boolNat (fl.cf || fl.zf)) (dst := .u (e.nextU + 8) 8) (a := .u e.nextU 1)
      (scratch_read_u_eq (v := boolNat (fl.cf || fl.zf))) (scratch_write_u (by omega) (Or.inr (Or.inr rfl))) (by rfl) rfl]
    rfl
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h12 : (cond == Vex.condNBE) = true
  · simp only [h12, ↓reduceIte, Except.ok.injEq] at hcd hres
    cases hcd; cases hres
    let s1 : Scratch := { sc with temps := (e.nextU, 1, boolNat (fl.cf || fl.zf)) :: sc.temps }
    let s2 : Scratch := { s1 with temps := (e.nextU + 8, 1, boolNat (!(fl.cf || fl.zf))) :: s1.temps }
    let s3 : Scratch := { s2 with temps := (e.nextU + 8 + 8, 8, boolNat (!(fl.cf || fl.zf))) :: s2.temps }
    have he1 := scratchExt_alloc hmod htb 1 (boolNat (fl.cf || fl.zf))
    have he2 := scratchExt_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 1 (boolNat (!(fl.cf || fl.zf)))
    have he3 := scratchExt_alloc (b := e.nextU + 8 + 8) (by omega) he2.tempsBound 8 (boolNat (!(fl.cf || fl.zf)))
    refine ⟨s3, _, rfl, rfl, rfl, ?_, he1.trans (he2.trans he3), rfl,
      fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOps]; omega, scratch_read_u_eq⟩
    dsimp only [EmitL.freshU]
    rw [runPureOps_binary .INT_OR (boolNat (fl.cf || fl.zf)) hr.1 hr.2.2.1 (scratch_write_u hmod (Or.inl rfl))
      (by rw [hsz.1, hsz.2.2.1]; rfl) (boolNat_or fl.cf fl.zf)]
    rw [runPureOps_unary .BOOL_NEGATE (boolNat (!(fl.cf || fl.zf))) (dst := .u (e.nextU + 8) 1) (a := .u e.nextU 1)
      (scratch_read_u_eq (v := boolNat (fl.cf || fl.zf))) (scratch_write_u (by omega) (Or.inl rfl)) (by rfl) (boolNat_neg _)]
    rw [runPureOps_unary .INT_ZEXT (boolNat (!(fl.cf || fl.zf))) (dst := .u (e.nextU + 8 + 8) 8) (a := .u (e.nextU + 8) 1)
      (scratch_read_u_eq (v := boolNat (!(fl.cf || fl.zf)))) (scratch_write_u (by omega) (Or.inr (Or.inr rfl))) (by rfl) rfl]
    rfl
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at hres
  cases hres

theorem emitArchCond_sim {e e' : EmitL} {sc : Scratch} {vn : Varnode} {cond : Nat} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hfl : sc.regs.cf < 2 ∧ sc.regs.pf < 2 ∧ sc.regs.zf < 2 ∧ sc.regs.sf < 2 ∧ sc.regs.of_ < 2)
    (hcd : Vex.evalCondCode cond ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩ = .ok b)
    (hemit : e.emitArchCond cond = .ok (vn, e')) :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      runPureOps ops sc = .ok sc' ∧
      ScratchExt e.nextU e'.nextU sc sc' ∧
      vn.size = 8 ∧ VnBound e'.nextU vn ∧
      sc'.read vn = .ok (boolNat b) := by
  have hhr : sc.read .CF = .ok (boolNat (sc.regs.cf == 1)) ∧
             sc.read .PF = .ok (boolNat (sc.regs.pf == 1)) ∧
             sc.read .ZF = .ok (boolNat (sc.regs.zf == 1)) ∧
             sc.read .SF = .ok (boolNat (sc.regs.sf == 1)) ∧
             sc.read .OF = .ok (boolNat (sc.regs.of_ == 1)) := by
    simp [Scratch.read, boolNat_beq1' hfl.1, boolNat_beq1' hfl.2.1, boolNat_beq1' hfl.2.2.1,
      boolNat_beq1' hfl.2.2.2.1, boolNat_beq1' hfl.2.2.2.2]
  exact emitPickCond_sim hmod htb ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
     (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    hhr hcd vn e' hemit

theorem emitLazyCond_sim {e e' : EmitL} {sc : Scratch} {u1 u2 vn : Varnode}
    {cond opCode d1 d2 : Nat} {fl : Vex.Flags} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : u1.size = 8) (hsz2 : u2.size = 8)
    (hb1 : VnBound e.nextU u1) (hb2 : VnBound e.nextU u2)
    (hr1 : sc.read u1 = .ok d1) (hr2 : sc.read u2 = .ok d2)
    (hd1 : d1 < Vex.bitMod 64) (hd2 : d2 < Vex.bitMod 64)
    (hfl : Vex.evalFlags opCode d1 d2 = .ok fl)
    (hcd : Vex.evalCondCode cond fl = .ok b)
    (hemit : e.emitLazyCond cond opCode u1 u2 = .ok (vn, e')) :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      runPureOps ops sc = .ok sc' ∧
      ScratchExt e.nextU e'.nextU sc sc' ∧
      vn.size = 8 ∧ VnBound e'.nextU vn ∧
      sc'.read vn = .ok (boolNat b) := by
  unfold EmitL.emitLazyCond at hemit
  by_cases hcopy : opCode == Vex.ccOpCopy
  · have hcopy' : opCode = Vex.ccOpCopy := by simpa using hcopy
    subst hcopy'
    simp only [beq_self_eq_true, ↓reduceIte, Except.bind, bind, pure, Except.pure] at hemit
    have hflEq : fl = ⟨(d1 &&& 1) != 0, ((d1 / 4) &&& 1) != 0, ((d1 / 64) &&& 1) != 0,
        ((d1 / 128) &&& 1) != 0, ((d1 / 2048) &&& 1) != 0⟩ := by
      unfold Vex.evalFlags at hfl
      simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hfl
      exact hfl.symm
    subst hflEq
    -- 5 bit tests into fresh 1-byte temps at e.nextU, e.nextU+16, e.nextU+32, e.nextU+48, e.nextU+64
    let e0 := { e with nextU := e.nextU + 8 }
    have htb0 : ∀ off n w, (off, n, w) ∈ sc.temps → off < e0.nextU := fun o n w h => by have := htb o n w h; dsimp [e0]; omega
    obtain ⟨s1, ops1, hops1, htmps1, hpend1, hnext1, hrun1, hregs1, htb1, hold1, hcf1⟩ :=
      emitBitTest_u_sim (e := e0) (bit := 0) (dstOff := e.nextU) (by dsimp [e0]; omega) htb0 hsz1 (by decide) hmod (by dsimp [e0]; omega) hr1
    let e1 := e0.emitBitTest u1 0 (.u e.nextU 1)
    have hn1 : e1.nextU = e.nextU + 16 := by change (e0.emitBitTest u1 0 (.u e.nextU 1)).nextU = _; rw [hnext1]
    let e1' := { e1 with nextU := e1.nextU + 8 }
    have htb1' : ∀ off n w, (off, n, w) ∈ s1.temps → off < e1'.nextU := fun o n w h => by have := htb1 o n w h; dsimp [e1', e0] at *; omega
    have hu1_1 : s1.read u1 = .ok d1 :=
      (read_preserve_of_regs_eq hregs1 (fun o n ho => hold1 o n (by dsimp [e0]; omega) (by omega)) hb1).trans hr1
    obtain ⟨s2, ops2, hops2, htmps2, hpend2, hnext2, hrun2, hregs2, htb2, hold2, hpf2⟩ :=
      emitBitTest_u_sim (e := e1') (bit := 2) (dstOff := e1.nextU) (by dsimp [e1']; omega) htb1' hsz1 (by decide) (by omega) (by dsimp [e1']; omega) hu1_1
    let e2 := e1'.emitBitTest u1 2 (.u e1.nextU 1)
    have hn2 : e2.nextU = e.nextU + 32 := by change (e1'.emitBitTest u1 2 (.u e1.nextU 1)).nextU = _; rw [hnext2]; dsimp [e1']; omega
    let e2' := { e2 with nextU := e2.nextU + 8 }
    have htb2' : ∀ off n w, (off, n, w) ∈ s2.temps → off < e2'.nextU := fun o n w h => by have := htb2 o n w h; dsimp [e2', e1'] at *; omega
    have hu1_2 : s2.read u1 = .ok d1 :=
      (read_preserve_of_regs_eq hregs2 (fun o n ho => hold2 o n (by dsimp [e1']; omega) (by omega)) hb1).trans hu1_1
    obtain ⟨s3, ops3, hops3, htmps3, hpend3, hnext3, hrun3, hregs3, htb3, hold3, hzf3⟩ :=
      emitBitTest_u_sim (e := e2') (bit := 6) (dstOff := e2.nextU) (by dsimp [e2']; omega) htb2' hsz1 (by decide) (by omega) (by dsimp [e2']; omega) hu1_2
    let e3 := e2'.emitBitTest u1 6 (.u e2.nextU 1)
    have hn3 : e3.nextU = e.nextU + 48 := by change (e2'.emitBitTest u1 6 (.u e2.nextU 1)).nextU = _; rw [hnext3]; dsimp [e2']; omega
    let e3' := { e3 with nextU := e3.nextU + 8 }
    have htb3' : ∀ off n w, (off, n, w) ∈ s3.temps → off < e3'.nextU := fun o n w h => by have := htb3 o n w h; dsimp [e3', e2'] at *; omega
    have hu1_3 : s3.read u1 = .ok d1 :=
      (read_preserve_of_regs_eq hregs3 (fun o n ho => hold3 o n (by dsimp [e2']; omega) (by omega)) hb1).trans hu1_2
    obtain ⟨s4, ops4, hops4, htmps4, hpend4, hnext4, hrun4, hregs4, htb4, hold4, hsf4⟩ :=
      emitBitTest_u_sim (e := e3') (bit := 7) (dstOff := e3.nextU) (by dsimp [e3']; omega) htb3' hsz1 (by decide) (by omega) (by dsimp [e3']; omega) hu1_3
    let e4 := e3'.emitBitTest u1 7 (.u e3.nextU 1)
    have hn4 : e4.nextU = e.nextU + 64 := by change (e3'.emitBitTest u1 7 (.u e3.nextU 1)).nextU = _; rw [hnext4]; dsimp [e3']; omega
    let e4' := { e4 with nextU := e4.nextU + 8 }
    have htb4' : ∀ off n w, (off, n, w) ∈ s4.temps → off < e4'.nextU := fun o n w h => by have := htb4 o n w h; dsimp [e4', e3'] at *; omega
    have hu1_4 : s4.read u1 = .ok d1 :=
      (read_preserve_of_regs_eq hregs4 (fun o n ho => hold4 o n (by dsimp [e3']; omega) (by omega)) hb1).trans hu1_3
    obtain ⟨s5, ops5, hops5, htmps5, hpend5, hnext5, hrun5, hregs5, htb5, hold5, hof5⟩ :=
      emitBitTest_u_sim (e := e4') (bit := 11) (dstOff := e4.nextU) (by dsimp [e4']; omega) htb4' hsz1 (by decide) (by omega) (by dsimp [e4']; omega) hu1_4
    let e5 := e4'.emitBitTest u1 11 (.u e4.nextU 1)
    have hn5 : e5.nextU = e.nextU + 80 := by change (e4'.emitBitTest u1 11 (.u e4.nextU 1)).nextU = _; rw [hnext5]; dsimp [e4']; omega
    have hcf5 : s5.read (.u e.nextU 1) = .ok (boolNat ((d1 &&& 1) != 0)) := by
      rw [hold5 _ _ (by dsimp [e4']; omega) (by omega), hold4 _ _ (by dsimp [e3']; omega) (by omega),
          hold3 _ _ (by dsimp [e2']; omega) (by omega), hold2 _ _ (by dsimp [e1']; omega) (by omega)]
      simpa using hcf1
    have hpf5 : s5.read (.u e1.nextU 1) = .ok (boolNat (((d1 / 4) &&& 1) != 0)) := by
      rw [hold5 _ _ (by dsimp [e4']; omega) (by omega), hold4 _ _ (by dsimp [e3']; omega) (by omega),
          hold3 _ _ (by dsimp [e2']; omega) (by omega)]
      simpa using hpf2
    have hzf5 : s5.read (.u e2.nextU 1) = .ok (boolNat (((d1 / 64) &&& 1) != 0)) := by
      rw [hold5 _ _ (by dsimp [e4']; omega) (by omega), hold4 _ _ (by dsimp [e3']; omega) (by omega)]
      simpa using hzf3
    have hsf5 : s5.read (.u e3.nextU 1) = .ok (boolNat (((d1 / 128) &&& 1) != 0)) := by
      rw [hold5 _ _ (by dsimp [e4']; omega) (by omega)]
      simpa using hsf4
    have hof5' : s5.read (.u e4.nextU 1) = .ok (boolNat (((d1 / 2048) &&& 1) != 0)) := by simpa using hof5
    have htb5' : ∀ off n w, (off, n, w) ∈ s5.temps → off < e5.nextU := fun o n w h => by have := htb5 o n w h; dsimp [e4'] at this; omega
    obtain ⟨s6, ops6, hops6, htmps6, hpend6, hrun6, hext6, hsz6, hb6, hrd6⟩ :=
      emitPickCond_sim (e := e5) (sc := s5) (by omega) htb5' ⟨rfl, rfl, rfl, rfl, rfl⟩
        ⟨(fun _ _ h => by cases h; omega),
         (fun _ _ h => by cases h; change e1.nextU < e5.nextU; omega),
         (fun _ _ h => by cases h; change e2.nextU < e5.nextU; omega),
         (fun _ _ h => by cases h; change e3.nextU < e5.nextU; omega),
         (fun _ _ h => by cases h; change e4.nextU < e5.nextU; omega)⟩
        ⟨hcf5, hpf5, hzf5, hsf5, hof5'⟩ hcd vn e' hemit
    have hext05 : ScratchExt e.nextU e5.nextU sc s5 := by
      refine ⟨by omega, by omega,
        hregs5.trans (hregs4.trans (hregs3.trans (hregs2.trans hregs1))), htb5', ?_⟩
      intro vn' hvn'
      exact read_preserve_of_regs_eq (hregs5.trans (hregs4.trans (hregs3.trans (hregs2.trans hregs1))))
        (fun off sz hlt =>
          (hold5 off sz (by dsimp [e4']; omega) (by omega)).trans
            ((hold4 off sz (by dsimp [e3']; omega) (by omega)).trans
              ((hold3 off sz (by dsimp [e2']; omega) (by omega)).trans
                ((hold2 off sz (by dsimp [e1']; omega) (by omega)).trans
                  (hold1 off sz (by dsimp [e0]; omega) (by omega)))))) hvn'
    refine ⟨s6, ops1 ++ ops2 ++ ops3 ++ ops4 ++ ops5 ++ ops6,
      by rw [hops6]; dsimp [e5]; rw [hops5]; dsimp [e4', e4]; rw [hops4]; dsimp [e3', e3]; rw [hops3]; dsimp [e2', e2]; rw [hops2]; dsimp [e1', e1]; rw [hops1]; simp [e0, List.append_assoc],
      by rw [htmps6, htmps5, htmps4, htmps3, htmps2, htmps1],
      by rw [hpend6, hpend5, hpend4, hpend3, hpend2, hpend1],
      by rw [runPureOps_append (by rw [runPureOps_append (by rw [runPureOps_append (by rw [runPureOps_append (by rw [runPureOps_append hrun1, hrun2]), hrun3]), hrun4]), hrun5]), hrun6],
      hext05.trans hext6, hsz6, hb6, hrd6⟩
  · simp only [hcopy, Bool.false_eq_true, ↓reduceIte] at hemit
    by_cases hshr : opCode == Vex.ccOpShrQ
    · have hshr' : opCode = Vex.ccOpShrQ := by simpa using hshr
      subst hshr'
      simp only [beq_self_eq_true, ↓reduceIte, Except.bind, bind, pure, Except.pure] at hemit
      have hflEq : fl = ⟨(d2 &&& 1) != 0, Vex.parity8 (d1 % 256), d1 == 0,
          (BitVec.ofNat 64 d1).toInt < 0, (((d1 ^^^ d2) / Vex.bitMod 63) &&& 1) != 0⟩ := by
        unfold Vex.evalFlags at hfl
        have h1 : (Vex.ccOpShrQ == Vex.ccOpCopy) = false := rfl
        have h2 : (Vex.ccOpShrQ == Vex.ccOpSubQ) = false := rfl
        have h3 : (Vex.ccOpShrQ == Vex.ccOpLogicB) = false := rfl
        have h4 : (Vex.ccOpShrQ == Vex.ccOpLogicL) = false := rfl
        simp only [h1, h2, h3, h4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2, Except.ok.injEq] at hfl
        exact hfl.symm
      subst hflEq
      let e0 := { e with nextU := e.nextU + 8 }
      have htb0 : ∀ off n w, (off, n, w) ∈ sc.temps → off < e0.nextU := fun o n w h => by have := htb o n w h; dsimp [e0]; omega
      obtain ⟨s1, ops1, hops1, htmps1, hpend1, hnext1, hrun1, hregs1, htb1, hold1, hcf1⟩ :=
        emitBitTest_u_sim (e := e0) (bit := 0) (dstOff := e.nextU) (by dsimp [e0]; omega) htb0 hsz2 (by decide) hmod (by dsimp [e0]; omega) hr2
      let e1 := e0.emitBitTest u2 0 (.u e.nextU 1)
      have hn1 : e1.nextU = e.nextU + 16 := by change (e0.emitBitTest u2 0 (.u e.nextU 1)).nextU = _; rw [hnext1]
      let e1' := { e1 with nextU := e1.nextU + 8 }
      have htb1' : ∀ off n w, (off, n, w) ∈ s1.temps → off < e1'.nextU := fun o n w h => by have := htb1 o n w h; dsimp [e1', e0] at *; omega
      have hu1_1 : s1.read u1 = .ok d1 :=
        (read_preserve_of_regs_eq hregs1 (fun o n ho => hold1 o n (by dsimp [e0]; omega) (by omega)) hb1).trans hr1
      have hu2_1 : s1.read u2 = .ok d2 :=
        (read_preserve_of_regs_eq hregs1 (fun o n ho => hold1 o n (by dsimp [e0]; omega) (by omega)) hb2).trans hr2
      obtain ⟨s2, ops2, hops2, htmps2, hpend2, hnext2, hrun2, hregs2, htb2, hold2, hpf2⟩ :=
        emitParity8_u_sim (e := e1') (dstOff := e1.nextU) (by dsimp [e1']; omega) htb1' hsz1 (by omega) (by dsimp [e1']; omega) hu1_1
      let e2 := e1'.emitParity8 u1 (.u e1.nextU 1)
      have hn2 : e2.nextU = e.nextU + 48 := by change (e1'.emitParity8 u1 (.u e1.nextU 1)).nextU = _; rw [hnext2]; dsimp [e1']; omega
      have hu1_2 : s2.read u1 = .ok d1 :=
        (read_preserve_of_regs_eq hregs2 (fun o n ho => hold2 o n (by dsimp [e1']; omega) (by omega)) hb1).trans hu1_1
      have hu2_2 : s2.read u2 = .ok d2 :=
        (read_preserve_of_regs_eq hregs2 (fun o n ho => hold2 o n (by dsimp [e1']; omega) (by omega)) hb2).trans hu2_1
      have htb2' : ∀ off n w, (off, n, w) ∈ s2.temps → off < e2.nextU := fun o n w h => by have := htb2 o n w h; dsimp [e1'] at this; omega
      let vZf := if d1 = 0 then 1 else 0
      let vSf := if (BitVec.ofNat 64 d1).toInt < (BitVec.ofNat 64 0).toInt then 1 else 0
      let vSf2 := if (BitVec.ofNat 64 d2).toInt < (BitVec.ofNat 64 0).toInt then 1 else 0
      let vOf := if vSf = vSf2 then 0 else 1
      let s3 : Scratch := { s2 with temps := (e2.nextU, 1, vZf) :: s2.temps }
      let s4 : Scratch := { s3 with temps := (e2.nextU + 8, 1, vSf) :: s3.temps }
      let s5 : Scratch := { s4 with temps := (e2.nextU + 16, 1, vSf) :: s4.temps }
      let s6 : Scratch := { s5 with temps := (e2.nextU + 24, 1, vSf2) :: s5.temps }
      let s7 : Scratch := { s6 with temps := (e2.nextU + 32, 1, vOf) :: s6.temps }
      have he3 := scratchExt_alloc (b := e2.nextU) (by omega) htb2' 1 vZf
      have he4 := scratchExt_alloc (b := e2.nextU + 8) (by omega) he3.tempsBound 1 vSf
      have he5 := scratchExt_alloc (b := e2.nextU + 16) (by omega) he4.tempsBound 1 vSf
      have he6 := scratchExt_alloc (b := e2.nextU + 24) (by omega) he5.tempsBound 1 vSf2
      have he7 := scratchExt_alloc (b := e2.nextU + 32) (by omega) he6.tempsBound 1 vOf
      have hrun37 : runPureOps [
          .binary .INT_EQUAL (.u e2.nextU 1) u1 (.k 8 0),
          .binary .INT_SLESS (.u (e2.nextU + 8) 1) u1 (.k 8 0),
          .binary .INT_SLESS (.u (e2.nextU + 16) 1) u1 (.k 8 0),
          .binary .INT_SLESS (.u (e2.nextU + 24) 1) u2 (.k 8 0),
          .binary .INT_NOTEQUAL (.u (e2.nextU + 32) 1) (.u (e2.nextU + 16) 1) (.u (e2.nextU + 24) 1)] s2 = .ok s7 := by
        have hb1_2 : VnBound e2.nextU u1 := vnBound_mono (by omega) hb1
        have hb2_2 : VnBound e2.nextU u2 := vnBound_mono (by omega) hb2
        rw [runPureOps_binary .INT_EQUAL vZf hu1_2 (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
          (scratch_write_u (by omega) (Or.inl rfl)) (by rw [hsz1]; rfl) rfl]
        rw [runPureOps_binary .INT_SLESS vSf ((he3.readOld u1 hb1_2).trans hu1_2) (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
          (scratch_write_u (by omega) (Or.inl rfl)) (by rw [hsz1]; rfl) (by rw [hsz1]; rfl)]
        rw [runPureOps_binary .INT_SLESS vSf (((he3.trans he4).readOld u1 hb1_2).trans hu1_2) (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
          (scratch_write_u (by omega) (Or.inl rfl)) (by rw [hsz1]; rfl) (by rw [hsz1]; rfl)]
        rw [runPureOps_binary .INT_SLESS vSf2 (((he3.trans (he4.trans he5)).readOld u2 hb2_2).trans hu2_2) (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
          (scratch_write_u (by omega) (Or.inl rfl)) (by rw [hsz2]; rfl) (by rw [hsz2]; rfl)]
        rw [runPureOps_binary .INT_NOTEQUAL vOf (by rw [scratch_read_u_ne (by omega)]; exact scratch_read_u_eq)
          scratch_read_u_eq (scratch_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
        rfl
      have he37 := he3.trans (he4.trans (he5.trans (he6.trans he7)))
      let e7 : EmitL := {
        nextU := e2.nextU + 8 + 8 + 8 + 8 + 8
        ops := e2.ops ++ [
          .binary .INT_EQUAL (.u e2.nextU 1) u1 (.k 8 0),
          .binary .INT_SLESS (.u (e2.nextU + 8) 1) u1 (.k 8 0),
          .binary .INT_SLESS (.u (e2.nextU + 16) 1) u1 (.k 8 0),
          .binary .INT_SLESS (.u (e2.nextU + 24) 1) u2 (.k 8 0),
          .binary .INT_NOTEQUAL (.u (e2.nextU + 32) 1) (.u (e2.nextU + 16) 1) (.u (e2.nextU + 24) 1)]
        tmps := e2.tmps
        pending := e2.pending
      }
      have hcf7 : s7.read (.u e.nextU 1) = .ok (boolNat ((d2 &&& 1) != 0)) := by
        rw [he37.readOld _ (fun _ _ h => by cases h; omega),
            hold2 _ _ (by dsimp [e1']; omega) (by omega)]
        simpa using hcf1
      have hpf7 : s7.read (.u e1.nextU 1) = .ok (boolNat (Vex.parity8 (d1 % 256))) := by
        rw [he37.readOld _ (fun _ _ h => by cases h; omega)]
        exact hpf2
      have hzf7 : s7.read (.u e2.nextU 1) = .ok (boolNat (d1 == 0)) := by
        have h : s7.read (.u e2.nextU 1) = .ok vZf :=
          ((he4.trans (he5.trans (he6.trans he7))).readOld _ (fun _ _ h => by cases h; omega)).trans scratch_read_u_eq
        rw [h]; congr 1; by_cases hz : d1 = 0 <;> simp [vZf, hz, boolNat]
      have hsf7 : s7.read (.u (e2.nextU + 8) 1) = .ok (boolNat (decide ((BitVec.ofNat 64 d1).toInt < 0))) := by
        have h : s7.read (.u (e2.nextU + 8) 1) = .ok vSf :=
          ((he5.trans (he6.trans he7)).readOld _ (fun _ _ h => by cases h; omega)).trans scratch_read_u_eq
        rw [h]; congr 1
        have h0 : (BitVec.ofNat 64 0).toInt = 0 := rfl
        by_cases hs : (BitVec.ofNat 64 d1).toInt < 0 <;> simp [vSf, h0, hs, boolNat]
      have hof7 : s7.read (.u (e2.nextU + 32) 1) = .ok (boolNat ((((d1 ^^^ d2) / Vex.bitMod 63) &&& 1) != 0)) := by
        rw [← shrq_of_sless d1 d2 hd1 hd2]
        exact scratch_read_u_eq
      have hemit' : (let pick (f : Varnode) (neg : Bool) : Varnode × EmitL :=
          let (u1, e1) := if neg then let (u, e') := e7.freshU 1; (u, e'.addOp (.unary .BOOL_NEGATE u f)) else (f, e7)
          let (u8, e2) := e1.freshU 8
          (u8, e2.addOp (.unary .INT_ZEXT u8 u1))
        if cond == Vex.condO then Except.ok (pick (.u (e2.nextU + 32) 1) false)
        else if cond == Vex.condNO then Except.ok (pick (.u (e2.nextU + 32) 1) true)
        else if cond == Vex.condB then Except.ok (pick (.u e.nextU 1) false)
        else if cond == Vex.condNB then Except.ok (pick (.u e.nextU 1) true)
        else if cond == Vex.condZ then Except.ok (pick (.u e2.nextU 1) false)
        else if cond == Vex.condNZ then Except.ok (pick (.u e2.nextU 1) true)
        else if cond == Vex.condS then Except.ok (pick (.u (e2.nextU + 8) 1) false)
        else if cond == Vex.condNS then Except.ok (pick (.u (e2.nextU + 8) 1) true)
        else if cond == Vex.condP then Except.ok (pick (.u e1.nextU 1) false)
        else if cond == Vex.condNP then Except.ok (pick (.u e1.nextU 1) true)
        else if cond == Vex.condBE then
          let (uOr, em) := e7.freshU 1; let (u8, em) := em.freshU 8
          Except.ok (u8, em.addOps [.binary .INT_OR uOr (.u e.nextU 1) (.u e2.nextU 1), .unary .INT_ZEXT u8 uOr])
        else if cond == Vex.condNBE then
          let (uOr, em) := e7.freshU 1; let (uNeg, em) := em.freshU 1; let (u8, em) := em.freshU 8
          Except.ok (u8, em.addOps [.binary .INT_OR uOr (.u e.nextU 1) (.u e2.nextU 1), .unary .BOOL_NEGATE uNeg uOr, .unary .INT_ZEXT u8 uNeg])
        else Except.error (BridgeError.unsupportedCondCode cond)) = Except.ok (vn, e') := by
        simpa [e7, e2, e1', e1, e0, EmitL.freshU, EmitL.addOp, EmitL.addOps, List.append_assoc, Nat.add_assoc] using hemit
      have htb7 : ∀ off n w, (off, n, w) ∈ s7.temps → off < e7.nextU :=
        fun o n w hm => by have := he37.tempsBound o n w hm; dsimp [e7]; omega
      obtain ⟨s8, ops8, hops8, htmps8, hpend8, hrun8, hext8, hsz8, hb8, hrd8⟩ :=
        emitPickCond_sim (e := e7) (sc := s7) (by dsimp [e7]; omega)
          htb7 ⟨rfl, rfl, rfl, rfl, rfl⟩
          ⟨(fun _ _ h => by cases h; dsimp [e7]; omega),
           (fun _ _ h => by cases h; dsimp [e7]; omega),
           (fun _ _ h => by cases h; dsimp [e7]; omega),
           (fun _ _ h => by cases h; dsimp [e7]; omega),
           (fun _ _ h => by cases h; dsimp [e7]; omega)⟩
          ⟨hcf7, hpf7, hzf7, hsf7, hof7⟩ hcd vn e' hemit'
      have hext02 : ScratchExt e.nextU e2.nextU sc s2 := by
        refine ⟨by omega, by omega, hregs2.trans hregs1, htb2', ?_⟩
        intro vn' hvn'
        exact read_preserve_of_regs_eq (hregs2.trans hregs1)
          (fun off sz hlt => (hold2 off sz (by dsimp [e1']; omega) (by omega)).trans
            (hold1 off sz (by dsimp [e0]; omega) (by omega))) hvn'
      have he37' : ScratchExt e2.nextU e7.nextU s2 s7 := he37
      refine ⟨s8, ops1 ++ ops2 ++ [
          .binary .INT_EQUAL (.u e2.nextU 1) u1 (.k 8 0),
          .binary .INT_SLESS (.u (e2.nextU + 8) 1) u1 (.k 8 0),
          .binary .INT_SLESS (.u (e2.nextU + 16) 1) u1 (.k 8 0),
          .binary .INT_SLESS (.u (e2.nextU + 24) 1) u2 (.k 8 0),
          .binary .INT_NOTEQUAL (.u (e2.nextU + 32) 1) (.u (e2.nextU + 16) 1) (.u (e2.nextU + 24) 1)] ++ ops8,
        by rw [hops8]; dsimp [e7, e2]; rw [hops2]; dsimp [e1', e1]; rw [hops1]; simp [e0, List.append_assoc],
        by rw [htmps8]; dsimp [e7]; rw [htmps2, htmps1],
        by rw [hpend8]; dsimp [e7]; rw [hpend2, hpend1],
        by rw [runPureOps_append (by rw [runPureOps_append (by rw [runPureOps_append hrun1, hrun2]), hrun37]), hrun8],
        hext02.trans (he37'.trans hext8), hsz8, hb8, hrd8⟩
    · simp [hshr, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hemit

theorem commitFlags_sim {e e' : EmitL} {sc : Scratch} {opCode d1 d2 : Nat}
    {uDep1 : Varnode} {uDep2? : Option Varnode}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : uDep1.size = 8) (hb1 : VnBound e.nextU uDep1)
    (hr1 : sc.read uDep1 = .ok d1) (hd1 : d1 < Vex.bitMod 64)
    (h2 : ∀ u2, uDep2? = some u2 → u2.size = 8 ∧ VnBound e.nextU u2 ∧ sc.read u2 = .ok d2 ∧ d2 < Vex.bitMod 64)
    (hcom : e.commitFlags opCode uDep1 uDep2? = .ok e') :
    ∃ sc' ops fl,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = {} ∧
      e.nextU ≤ e'.nextU ∧ e'.nextU % 8 = 0 ∧
      runPureOps ops sc = .ok sc' ∧
      sc'.regs.rdi = sc.regs.rdi ∧ sc'.regs.rax = sc.regs.rax ∧
      sc'.regs.cf < 2 ∧ sc'.regs.pf < 2 ∧ sc'.regs.zf < 2 ∧ sc'.regs.sf < 2 ∧ sc'.regs.of_ < 2 ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e'.nextU) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) ∧
      Vex.evalFlags opCode d1 d2 = .ok fl ∧
      fl = ⟨sc'.regs.cf == 1, sc'.regs.pf == 1, sc'.regs.zf == 1, sc'.regs.sf == 1, sc'.regs.of_ == 1⟩ := by
  unfold EmitL.commitFlags at hcom
  by_cases hcopy : opCode == Vex.ccOpCopy
  · have hcopy' : opCode = Vex.ccOpCopy := by simpa using hcopy
    subst hcopy'
    simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcom
    subst hcom
    obtain ⟨s1, ops1, hops1, htmps1, _, hnext1, hrun1, htb1, hold1, hwr1⟩ :=
      emitBitTest_flag_sim (e := e) (bit := 0) (dst := .CF) hmod htb hsz1 (by decide) (Or.inl rfl) hr1
    have hs1 : s1 = { sc with regs.cf := boolNat (((d1 / 2 ^ 0) &&& 1) != 0), temps := (e.nextU, 8, d1 &&& 2 ^ 0) :: sc.temps } := by
      cases hwr1; rfl
    have hu1_1 : s1.read uDep1 = .ok d1 :=
      (read_preserve_of_flags (by simp [hs1]) (by simp [hs1]) hsz1 hold1 hb1).trans hr1
    let e1 := e.emitBitTest uDep1 0 .CF
    have hn1 : e1.nextU = e.nextU + 8 := hnext1
    obtain ⟨s2, ops2, hops2, htmps2, _, hnext2, hrun2, htb2, hold2, hwr2⟩ :=
      emitBitTest_flag_sim (e := e1) (bit := 2) (dst := .PF) (by omega) (by rw [hn1]; exact htb1) hsz1 (by decide) (Or.inr (Or.inl rfl)) hu1_1
    have hs2 : s2 = { s1 with regs.pf := boolNat (((d1 / 2 ^ 2) &&& 1) != 0), temps := (e1.nextU, 8, d1 &&& 2 ^ 2) :: s1.temps } := by
      cases hwr2; rfl
    have hu1_2 : s2.read uDep1 = .ok d1 :=
      (read_preserve_of_flags (by simp [hs2]) (by simp [hs2]) hsz1 (fun o n ho => hold2 o n (by omega)) hb1).trans hu1_1
    let e2 := e1.emitBitTest uDep1 2 .PF
    have hn2 : e2.nextU = e.nextU + 16 := by change (e1.emitBitTest uDep1 2 .PF).nextU = _; rw [hnext2]; omega
    obtain ⟨s3, ops3, hops3, htmps3, _, hnext3, hrun3, htb3, hold3, hwr3⟩ :=
      emitBitTest_flag_sim (e := e2) (bit := 6) (dst := .ZF) (by omega) (by rw [hn2]; exact fun o n w h => by have := htb2 o n w h; omega) hsz1 (by decide) (Or.inr (Or.inr (Or.inl rfl))) hu1_2
    have hs3 : s3 = { s2 with regs.zf := boolNat (((d1 / 2 ^ 6) &&& 1) != 0), temps := (e2.nextU, 8, d1 &&& 2 ^ 6) :: s2.temps } := by
      cases hwr3; rfl
    have hu1_3 : s3.read uDep1 = .ok d1 :=
      (read_preserve_of_flags (by simp [hs3]) (by simp [hs3]) hsz1 (fun o n ho => hold3 o n (by omega)) hb1).trans hu1_2
    let e3 := e2.emitBitTest uDep1 6 .ZF
    have hn3 : e3.nextU = e.nextU + 24 := by change (e2.emitBitTest uDep1 6 .ZF).nextU = _; rw [hnext3]; omega
    obtain ⟨s4, ops4, hops4, htmps4, _, hnext4, hrun4, htb4, hold4, hwr4⟩ :=
      emitBitTest_flag_sim (e := e3) (bit := 7) (dst := .SF) (by omega) (by rw [hn3]; exact fun o n w h => by have := htb3 o n w h; omega) hsz1 (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hu1_3
    have hs4 : s4 = { s3 with regs.sf := boolNat (((d1 / 2 ^ 7) &&& 1) != 0), temps := (e3.nextU, 8, d1 &&& 2 ^ 7) :: s3.temps } := by
      cases hwr4; rfl
    have hu1_4 : s4.read uDep1 = .ok d1 :=
      (read_preserve_of_flags (by simp [hs4]) (by simp [hs4]) hsz1 (fun o n ho => hold4 o n (by omega)) hb1).trans hu1_3
    let e4 := e3.emitBitTest uDep1 7 .SF
    have hn4 : e4.nextU = e.nextU + 32 := by change (e3.emitBitTest uDep1 7 .SF).nextU = _; rw [hnext4]; omega
    obtain ⟨s5, ops5, hops5, htmps5, _, hnext5, hrun5, htb5, hold5, hwr5⟩ :=
      emitBitTest_flag_sim (e := e4) (bit := 11) (dst := .OF) (by omega) (by rw [hn4]; exact fun o n w h => by have := htb4 o n w h; omega) hsz1 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hu1_4
    have hs5 : s5 = { s4 with regs.of_ := boolNat (((d1 / 2 ^ 11) &&& 1) != 0), temps := (e4.nextU, 8, d1 &&& 2 ^ 11) :: s4.temps } := by
      cases hwr5; rfl
    have hbn_eq : ∀ b : Bool, (boolNat b == 1) = b := fun b => by cases b <;> rfl
    refine ⟨s5, ops1 ++ ops2 ++ ops3 ++ ops4 ++ ops5, _,
      by simp [hops5, hops4, hops3, hops2, hops1, e4, e3, e2, e1, List.append_assoc],
      by simp [htmps5, htmps4, htmps3, htmps2, htmps1, e4, e3, e2, e1],
      rfl, by change e.nextU ≤ (e4.emitBitTest uDep1 11 .OF).nextU; rw [hnext5]; omega,
      by change (e4.emitBitTest uDep1 11 .OF).nextU % 8 = 0; rw [hnext5]; omega,
      by rw [runPureOps_append (by rw [runPureOps_append (by rw [runPureOps_append (by rw [runPureOps_append hrun1, hrun2]), hrun3]), hrun4]), hrun5],
      by simp [hs5, hs4, hs3, hs2, hs1], by simp [hs5, hs4, hs3, hs2, hs1],
      by simp [hs5, hs4, hs3, hs2, hs1, boolNat_lt2],
      by simp [hs5, hs4, hs3, hs2, hs1, boolNat_lt2],
      by simp [hs5, hs4, hs3, hs2, hs1, boolNat_lt2],
      by simp [hs5, hs4, hs3, hs2, hs1, boolNat_lt2],
      by simp [hs5, hs4, hs3, hs2, hs1, boolNat_lt2],
      by change ∀ o n w, _ → o < (e4.emitBitTest uDep1 11 .OF).nextU; rw [hnext5]; exact htb5,
      fun off n hlt => (hold5 off n (by omega)).trans
        ((hold4 off n (by omega)).trans
          ((hold3 off n (by omega)).trans
            ((hold2 off n (by omega)).trans (hold1 off n hlt)))),
      by rfl, by simp [hs5, hs4, hs3, hs2, hs1, hbn_eq]⟩
  · simp only [hcopy, Bool.false_eq_true, ↓reduceIte] at hcom
    by_cases hshr : opCode == Vex.ccOpShrQ
    · have hshr' : opCode = Vex.ccOpShrQ := by simpa using hshr
      subst hshr'
      simp only [beq_self_eq_true, ↓reduceIte] at hcom
      cases uDep2? with
      | none => simp [throw, throwThe, MonadExceptOf.throw] at hcom
      | some uDep2 =>
        simp only [pure, Except.pure, Except.ok.injEq] at hcom
        subst hcom
        obtain ⟨hsz2, hb2, hr2, hd2⟩ := h2 uDep2 rfl
        obtain ⟨s1, ops1, hops1, htmps1, _, hnext1, hrun1, htb1, hold1, hwr1⟩ :=
          emitBitTest_flag_sim (e := e) (bit := 0) (dst := .CF) hmod htb hsz2 (by decide) (Or.inl rfl) hr2
        have hs1 : s1 = { sc with regs.cf := boolNat (((d2 / 2 ^ 0) &&& 1) != 0), temps := (e.nextU, 8, d2 &&& 2 ^ 0) :: sc.temps } := by
          cases hwr1; rfl
        have hu1_1 : s1.read uDep1 = .ok d1 :=
          (read_preserve_of_flags (by simp [hs1]) (by simp [hs1]) hsz1 hold1 hb1).trans hr1
        have hu2_1 : s1.read uDep2 = .ok d2 :=
          (read_preserve_of_flags (by simp [hs1]) (by simp [hs1]) hsz2 hold1 hb2).trans hr2
        let e1 := e.emitBitTest uDep2 0 .CF
        have hn1 : e1.nextU = e.nextU + 8 := hnext1
        obtain ⟨s2, ops2, hops2, htmps2, _, hnext2, hrun2, hregs2, htb2, hold2⟩ :=
          emitParity8_pf_sim (e := e1) (by omega) (by rw [hn1]; exact htb1) hsz1 hu1_1
        let e2 := e1.emitParity8 uDep1 .PF
        have hn2 : e2.nextU = e.nextU + 32 := by change (e1.emitParity8 uDep1 .PF).nextU = _; rw [hnext2]; omega
        have hu1_2 : s2.read uDep1 = .ok d1 :=
          (read_preserve_of_flags (by simp [hregs2]) (by simp [hregs2]) hsz1 (fun o n ho => hold2 o n (by omega)) hb1).trans hu1_1
        have hu2_2 : s2.read uDep2 = .ok d2 :=
          (read_preserve_of_flags (by simp [hregs2]) (by simp [hregs2]) hsz2 (fun o n ho => hold2 o n (by omega)) hb2).trans hu2_1
        let vZf := if d1 = 0 then 1 else 0
        let vSf := if (BitVec.ofNat 64 d1).toInt < (BitVec.ofNat 64 0).toInt then 1 else 0
        let vSf2 := if (BitVec.ofNat 64 d2).toInt < (BitVec.ofNat 64 0).toInt then 1 else 0
        let vOf := if vSf = vSf2 then 0 else 1
        let s3 : Scratch := { s2 with regs.zf := vZf }
        let s4 : Scratch := { s3 with regs.sf := vSf }
        let s5 : Scratch := { s4 with temps := (e2.nextU, 1, vSf) :: s4.temps }
        let s6 : Scratch := { s5 with temps := (e2.nextU + 8, 1, vSf2) :: s5.temps }
        let s7 : Scratch := { s6 with regs.of_ := vOf }
        have hrun37 : runPureOps [
            .binary .INT_EQUAL .ZF uDep1 (.k 8 0),
            .binary .INT_SLESS .SF uDep1 (.k 8 0),
            .binary .INT_SLESS (.u e2.nextU 1) uDep1 (.k 8 0),
            .binary .INT_SLESS (.u (e2.nextU + 8) 1) uDep2 (.k 8 0),
            .binary .INT_NOTEQUAL .OF (.u e2.nextU 1) (.u (e2.nextU + 8) 1)] s2 = .ok s7 := by
          have hu1_3 : s3.read uDep1 = .ok d1 :=
            (read_preserve_of_flags (s1 := s2) (s2 := s3) rfl rfl hsz1 (fun _ _ _ => rfl) hb1).trans hu1_2
          have hu1_4 : s4.read uDep1 = .ok d1 :=
            (read_preserve_of_flags (s1 := s3) (s2 := s4) rfl rfl hsz1 (fun _ _ _ => rfl) hb1).trans hu1_3
          have hu2_5 : s5.read uDep2 = .ok d2 :=
            (read_preserve_of_flags (s1 := s2) (s2 := s5) rfl rfl hsz2 (fun off n ho => by
              change ({ s4 with temps := (e2.nextU, 1, vSf) :: s2.temps } : Scratch).read (.u off n) = _
              rw [scratch_read_u_ne (by omega)]; rfl) hb2).trans hu2_2
          rw [runPureOps_binary .INT_EQUAL vZf (dst := .ZF) hu1_2 (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
            rfl (by rw [hsz1]; rfl) rfl]
          rw [runPureOps_binary .INT_SLESS vSf (dst := .SF) hu1_3 (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
            rfl (by rw [hsz1]; rfl) (by rw [hsz1]; rfl)]
          rw [runPureOps_binary .INT_SLESS vSf hu1_4 (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
            (scratch_write_u (by omega) (Or.inl rfl)) (by rw [hsz1]; rfl) (by rw [hsz1]; rfl)]
          rw [runPureOps_binary .INT_SLESS vSf2 hu2_5 (scratch_read_k (Or.inr (Or.inr rfl)) (by decide))
            (scratch_write_u (by omega) (Or.inl rfl)) (by rw [hsz2]; rfl) (by rw [hsz2]; rfl)]
          rw [runPureOps_binary .INT_NOTEQUAL vOf (dst := .OF) (by rw [scratch_read_u_ne (by omega)]; exact scratch_read_u_eq)
            scratch_read_u_eq rfl (by rfl) rfl]
          rfl
        have hbn_eq : ∀ b : Bool, (boolNat b == 1) = b := fun b => by cases b <;> rfl
        have hof_eq : vOf = boolNat ((((d1 ^^^ d2) / Vex.bitMod 63) &&& 1) != 0) :=
          shrq_of_sless d1 d2 hd1 hd2
        have hzf_eq : (vZf == 1) = (d1 == 0) := by by_cases h : d1 = 0 <;> simp [vZf, h]
        have hsf_eq : (vSf == 1) = decide ((BitVec.ofNat 64 d1).toInt < 0) := by
          have h0 : (BitVec.ofNat 64 0).toInt = 0 := rfl
          by_cases h : (BitVec.ofNat 64 d1).toInt < 0 <;> simp [vSf, h0, h]
        have hevFl : Vex.evalFlags Vex.ccOpShrQ d1 d2 =
            .ok ⟨(d2 &&& 1) != 0, Vex.parity8 (d1 % 256), d1 == 0,
              (BitVec.ofNat 64 d1).toInt < 0, (((d1 ^^^ d2) / Vex.bitMod 63) &&& 1) != 0⟩ := by
          unfold Vex.evalFlags
          have h1 : (Vex.ccOpShrQ == Vex.ccOpCopy) = false := rfl
          have h2 : (Vex.ccOpShrQ == Vex.ccOpSubQ) = false := rfl
          have h3 : (Vex.ccOpShrQ == Vex.ccOpLogicB) = false := rfl
          have h4 : (Vex.ccOpShrQ == Vex.ccOpLogicL) = false := rfl
          simp only [h1, h2, h3, h4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2]
        refine ⟨s7, ops1 ++ ops2 ++ [
            .binary .INT_EQUAL .ZF uDep1 (.k 8 0),
            .binary .INT_SLESS .SF uDep1 (.k 8 0),
            .binary .INT_SLESS (.u e2.nextU 1) uDep1 (.k 8 0),
            .binary .INT_SLESS (.u (e2.nextU + 8) 1) uDep2 (.k 8 0),
            .binary .INT_NOTEQUAL .OF (.u e2.nextU 1) (.u (e2.nextU + 8) 1)],
          _, by simp [hops2, hops1, e2, e1, EmitL.freshU, EmitL.addOp, EmitL.addOps, List.append_assoc],
          by simp [htmps2, htmps1, e1, EmitL.freshU, EmitL.addOp, EmitL.addOps],
          rfl, by dsimp [EmitL.freshU, EmitL.addOp, EmitL.addOps]; change e.nextU ≤ e2.nextU + 8 + 8; omega,
          by dsimp [EmitL.freshU, EmitL.addOp, EmitL.addOps]; change (e2.nextU + 8 + 8) % 8 = 0; omega,
          by rw [runPureOps_append (by rw [runPureOps_append hrun1, hrun2]), hrun37],
          by simp [s7, s6, s5, s4, s3, hregs2, hs1], by simp [s7, s6, s5, s4, s3, hregs2, hs1],
          by simp [s7, s6, s5, s4, s3, hregs2, hs1, boolNat_lt2],
          by simp [s7, s6, s5, s4, s3, hregs2, boolNat_lt2],
          by simp [s7, s6, s5, s4, s3, vZf]; by_cases h : d1 = 0 <;> simp [h],
          show s7.regs.sf < 2 by change vSf < 2; dsimp [vSf]; split <;> decide,
          by simp [s7, hof_eq, boolNat_lt2],
          ?_, ?_, hevFl,
          by simp [s7, s6, s5, s4, s3, hregs2, hs1, hbn_eq, hzf_eq, hsf_eq, hof_eq]⟩
        · intro off n w hm
          change off < e2.nextU + 8 + 8
          rcases List.mem_cons.mp hm with h1 | hm1
          · cases h1; omega
          · rcases List.mem_cons.mp hm1 with h2 | htl
            · cases h2; omega
            · have := htb2 off n w htl; omega
        · intro off n hlt
          change ({ regs := s7.regs, temps := (e2.nextU + 8, 1, vSf2) :: (e2.nextU, 1, vSf) :: s2.temps } : Scratch).read (.u off n) = _
          rw [scratch_read_u_ne_regs s7.regs s7.regs (by omega),
              scratch_read_u_ne_regs s7.regs s2.regs (by omega)]
          exact (hold2 off n (by omega)).trans (hold1 off n hlt)
    · simp [hshr, throw, throwThe, MonadExceptOf.throw] at hcom

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
