module

public import Silmaril.Machine.Ghidra.Varint.Short.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexBits
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexLength

/-! # Direct execution proof for the real LibVEX short `put` and `get` IRSBs -/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Codec (Layout State)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture

/-- Map VEX execution results on memory-backed codec calls into `Codec.Fault`. -/
def mapVexFault : Vex.Fault → Codec.Fault
  | .mem f => f
  | .exhausted => .exhausted
  | .badPC _ => .badPC
  | _ => .unsupported

@[expose] def mapVexCodecResult {α : Type} : Except Vex.Fault α → Except Codec.Fault α
  | .ok v => .ok v
  | .error e => .error (mapVexFault e)

/-- Three VEX IRSB blocks suffice for any short `put` or short `get` call. -/
@[expose] def vexCodecShortBudget : Nat := 4

private theorem find_c192 : vexCodecShortBlocks.find? (·.address == 192) = some codecBlock192 := rfl
private theorem find_c198 : vexCodecShortBlocks.find? (·.address == 198) = some codecBlock198 := rfl
private theorem find_c216 : vexCodecShortBlocks.find? (·.address == 216) = some codecBlock216 := rfl
private theorem find_c248 : vexCodecShortBlocks.find? (·.address == 248) = some codecBlock248 := rfl
private theorem find_c272 : vexCodecShortBlocks.find? (·.address == 272) = some codecBlock272 := rfl
private theorem find_c292 : vexCodecShortBlocks.find? (·.address == 292) = some codecBlock292 := rfl
private theorem find_c543 : vexCodecShortBlocks.find? (·.address == 543) = some codecBlock543 := rfl
private theorem find_c552 : vexCodecShortBlocks.find? (·.address == 552) = some codecBlock552 := rfl

private theorem execBlock_ret_helper {l : Layout} {b : Vex.Raw.Block} {g g' : Vex.Guest}
    {env' : Vex.TempEnv} {s s' : State} {body : List Vex.Raw.Stmt} {rs : Vex.RetSuffix}
    (hip : b.ipOffset = Vex.offRIP)
    (hjk : b.jumpKind = "Ijk_Ret")
    (hsplit : Vex.splitRetSuffix b.statements = (body, some rs))
    (hnext : b.next = .tmp rs.tRet)
    (hbody : Vex.execStmts .withMemory l b.types body g [] s = .ok (.inl (g', env', s')))
    (htemps : Vex.checkRetTemps b.types env' rs = .ok ()) :
    Vex.execBlock .withMemory l b g s = .ok (.done g' s') := by
  simp [Vex.execBlock, hip, hjk, hsplit, hnext, hbody, htemps, Except.bind, bind, pure, Except.pure]

private theorem execBlock_ret_err {l : Layout} {b : Vex.Raw.Block} {g : Vex.Guest}
    {s : State} {body : List Vex.Raw.Stmt} {rs : Vex.RetSuffix} {e : Vex.Fault}
    (hip : b.ipOffset = Vex.offRIP)
    (hjk : b.jumpKind = "Ijk_Ret")
    (hsplit : Vex.splitRetSuffix b.statements = (body, some rs))
    (hnext : b.next = .tmp rs.tRet)
    (hbody : Vex.execStmts .withMemory l b.types body g [] s = .error e) :
    Vex.execBlock .withMemory l b g s = .error e := by
  simp [Vex.execBlock, hip, hjk, hsplit, hnext, hbody, Except.bind, bind]

private theorem evalExpr_load8_ok {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv} {s t : State}
    {addrExpr : Vex.Raw.Expr} {addr v : Nat}
    (ha : Vex.evalExpr .withMemory l g env s addrExpr = .ok (64, addr, s))
    (hld : Codec.load l s addr = .ok (v, t)) :
    Vex.evalExpr .withMemory l g env s (.load .le 8 addrExpr) = .ok (8, v, t) := by
  simp [Vex.evalExpr, ha, hld, Except.bind, bind]

private theorem evalExpr_load8_err {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv} {s : State}
    {addrExpr : Vex.Raw.Expr} {addr : Nat} {f : Codec.Fault}
    (ha : Vex.evalExpr .withMemory l g env s addrExpr = .ok (64, addr, s))
    (hld : Codec.load l s addr = .error f) :
    Vex.evalExpr .withMemory l g env s (.load .le 8 addrExpr) = .error (.mem f) := by
  simp [Vex.evalExpr, ha, hld, Except.bind, bind]

private theorem execStmts_wrTmp_err {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {id w : Nat} {expr : Vex.Raw.Expr} {rest : List Vex.Raw.Stmt}
    {g : Vex.Guest} {env : Vex.TempEnv} {s : State} {e : Vex.Fault}
    (ht : types[id]? = some w) (hw : Vex.validWidth w = true)
    (hfresh : (env.find? (·.1 == id)).isSome = false)
    (heval : Vex.evalExpr mode l g env s expr = .error e) :
    Vex.execStmts mode l types (.wrTmp id expr :: rest) g env s = .error e := by
  simp [Vex.execStmts, ht, hw, hfresh, heval, Except.bind, bind]

private theorem load_implies_byteAt {l : Layout} {s t : State} {addr v : Nat}
    (h : Codec.load l s addr = .ok (v, t)) :
    ∃ b : UInt8, Short.byteAt? s addr = some b ∧ v = b.toNat ∧ t.base = s.base ∧ t.bytes = s.bytes := by
  unfold Codec.load at h
  cases hr : Codec.region l s .load addr 1 with
  | error f => simp [hr, Except.bind, bind] at h
  | ok tag =>
    simp only [hr, Except.bind, bind] at h
    unfold Codec.region at hr
    by_cases hbounds : (s.base ≤ addr && addr + 1 ≤ s.base + s.bytes.size) = true
    · cases hb : (s.bytes[addr - s.base]?).join with
      | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at h
      | some b =>
        simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hle : s.base ≤ addr := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds; exact hbounds.1
        exact ⟨b, by simp [Short.byteAt?, hle, hb], rfl, rfl, rfl⟩
    · simp [hbounds, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hr

private theorem layout_valid_buf1 (l : Layout) (hl : l.valid = true) :
    l.buffer + 1 < Vex.bitMod 64 := by
  simp only [Layout.valid, Bool.and_eq_true, decide_eq_true_eq] at hl
  unfold Vex.bitMod; omega

/-! ## Short `put` step lemmas & main theorem -/

private theorem step_c192 (l : Layout) (g : Vex.Guest) (s : State) :
    let taken := decide (g.rsi ≤ 127)
    let pc' := if taken then 248 else 198
    let g' : Vex.Guest := { g with ccOp := 8, ccDep1 := g.rsi, ccDep2 := 127, rip := pc' }
    Vex.execBlock .withMemory l codecBlock192 g s = .ok (.next pc' g' s) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  have h0 : Vex.execStmts .withMemory l codecBlock192.types codecBlock192.statements
        ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] s =
      if (if rsi ≤ 127 then 1 else 0) == 1 then
        .ok (.inr (.next 248 ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, 8, rsi, 127, ccNdep, 248⟩ s))
      else
        .ok (.inl (⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, 8, rsi, 127, ccNdep, 196⟩,
          [(3, 1, if rsi ≤ 127 then 1 else 0),
           (12, 1, if rsi ≤ 127 then 1 else 0),
           (8, 64, if rsi ≤ 127 then 1 else 0),
           (10, 64, if rsi ≤ 127 then 1 else 0),
           (11, 1, if rsi ≤ 127 then 1 else 0),
           (2, 64, rsi)], s)) := by
    dsimp only [codecBlock192]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put_rip (by decide)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_1Uto64" [.tmp 11]) = .ok (64, if rsi ≤ 127 then 1 else 0, s)
      change Except.ok (64, (if rsi ≤ 127 then 1 else 0) % 2, s) = _
      by_cases h : rsi ≤ 127 <;> simp [h])]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to1" [.tmp 8]) = .ok (1, if rsi ≤ 127 then 1 else 0, s)
      change Except.ok (1, (if rsi ≤ 127 then 1 else 0) % 2, s) = _
      by_cases h : rsi ≤ 127 <;> simp [h])]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_exit (by decide) (by rfl)]
  unfold Vex.execBlock
  have h1 : (codecBlock192.ipOffset == Vex.offRIP) = true := rfl
  have h2 : (codecBlock192.jumpKind == "Ijk_Ret") = false := rfl
  have h3 : (codecBlock192.jumpKind == "Ijk_Boring") = true := rfl
  have h4 : codecBlock192.next = .const 64 198 := rfl
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
    show (198 : Nat) < Vex.bitMod 64 by decide, h0]
  by_cases h : rsi ≤ 127 <;> simp [h, Except.bind, bind]

private theorem step_c198 (l : Layout) (g : Vex.Guest) (s : State) (hsmall : g.rsi ≤ 16383) :
    let g' : Vex.Guest := { g with ccOp := 8, ccDep1 := g.rsi, ccDep2 := 16383, rip := 216 }
    Vex.execBlock .withMemory l codecBlock198 g s = .ok (.next 216 g' s) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  dsimp only at hsmall
  have h0 : Vex.execStmts .withMemory l codecBlock198.types codecBlock198.statements
        ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] s =
      .ok (.inr (.next 216 ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, 8, rsi, 16383, ccNdep, 216⟩ s)) := by
    dsimp only [codecBlock198]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put_rip (by decide)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_CmpLE64U" [.tmp 2, .const 64 0x3fff]) = .ok (1, 1, s)
      change Except.ok (1, if rsi ≤ 0x3fff then 1 else 0, s) = _
      simp [show rsi ≤ 0x3fff from hsmall])]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_exit (by decide) (by rfl)]
    rfl
  unfold Vex.execBlock
  have h1 : (codecBlock198.ipOffset == Vex.offRIP) = true := rfl
  have h2 : (codecBlock198.jumpKind == "Ijk_Ret") = false := rfl
  have h3 : (codecBlock198.jumpKind == "Ijk_Boring") = true := rfl
  have h4 : codecBlock198.next = .const 64 207 := rfl
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
    show (207 : Nat) < Vex.bitMod 64 by decide, h0]
  rfl

private theorem step_c248 (l : Layout) (g : Vex.Guest) (s : State) :
    match Codec.store l s g.rdi 1 (g.rsi % 256) with
    | .ok t =>
      Vex.execBlock .withMemory l codecBlock248 g s =
        .ok (.done { g with rax := 1, rip := 256 } t)
    | .error f =>
      Vex.execBlock .withMemory l codecBlock248 g s = .error (.mem f) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  dsimp only
  have hsplit : Vex.splitRetSuffix codecBlock248.statements =
      (codecBlock248.statements.take 7, some ⟨256, 1, 1, 2, 3, 6⟩) := rfl
  cases hst : Codec.store l s rdi 1 (rsi % 256) with
  | error f =>
    apply execBlock_ret_err rfl rfl hsplit rfl
    dsimp only [codecBlock248, List.take]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    exact execStmts_store_err (by rfl) (by rfl) (Or.inl rfl) hst
  | ok t =>
    have hbody : Vex.execStmts .withMemory l codecBlock248.types (codecBlock248.statements.take 7)
        ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] s =
        .ok (.inl (⟨1, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, 256⟩,
          [(4, 8, rsi % 256), (0, 64, rdi)], t)) := by
      dsimp only [codecBlock248, List.take]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_store (by rfl) (by rfl) (Or.inl rfl) hst]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put_rip (by decide)]; dsimp only
      rfl
    exact execBlock_ret_helper rfl rfl hsplit rfl hbody (by rfl)

private theorem step_c216 (l : Layout) (g : Vex.Guest) (s : State)
    (hbuf : g.rdi + 1 < Vex.bitMod 64) (hsmall : g.rsi < 16384) :
    match Codec.store l s (g.rdi + 1) 1 (g.rsi % 128) with
    | .error f => Vex.execBlock .withMemory l codecBlock216 g s = .error (.mem f)
    | .ok t =>
      match Codec.store l t g.rdi 1 (128 + g.rsi / 128) with
      | .error f => Vex.execBlock .withMemory l codecBlock216 g s = .error (.mem f)
      | .ok u =>
        Vex.execBlock .withMemory l codecBlock216 g s =
          .ok (.done { g with rsi := g.rsi % 128, rax := 2, ccOp := 0x13, ccDep1 := (g.rsi / 128) ||| 0xffffff80, ccDep2 := 0, rip := 0xf0 } u) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  dsimp only at hbuf hsmall ⊢
  have hsplit : Vex.splitRetSuffix codecBlock216.statements =
      (codecBlock216.statements.take 31, some ⟨240, 1, 15, 16, 17, 41⟩) := rfl
  have hmod32 : rsi % Vex.bitMod 32 = rsi := Nat.mod_eq_of_lt (by unfold Vex.bitMod; omega)
  have hand127 : rsi &&& 127 = rsi % 128 := Nat.and_two_pow_sub_one_eq_mod rsi 7
  have hlt128 : rsi % 128 < 128 := Nat.mod_lt rsi (by decide)
  have hmod128_32 : (rsi % 128) % Vex.bitMod 32 = rsi % 128 := Nat.mod_eq_of_lt (by unfold Vex.bitMod; omega)
  have hmod128_256 : (rsi % 128) % 256 = rsi % 128 := Nat.mod_eq_of_lt (by omega)
  have haddr : (rdi + 1) % Vex.bitMod 64 = rdi + 1 := Nat.mod_eq_of_lt hbuf
  have hdiv : rsi / 128 < 128 := by omega
  have hdiv32 : (rsi / 128) % Vex.bitMod 32 = rsi / 128 := Nat.mod_eq_of_lt (by unfold Vex.bitMod; omega)
  have hor_lt32 : ((rsi / 128) ||| 0xffffff80) < Vex.bitMod 32 :=
    Nat.or_lt_two_pow (by omega) (by decide)
  have hor_mod32 : ((rsi / 128) ||| 0xffffff80) % Vex.bitMod 32 = (rsi / 128) ||| 0xffffff80 :=
    Nat.mod_eq_of_lt hor_lt32
  have hor_low8 : ((rsi / 128) ||| 0xffffff80) % 256 = 128 + rsi / 128 := by
    have hlow : ∀ n, n < 128 → (n ||| 0xffffff80) % 256 = 128 + n := by
      intro n hn
      have hdisj : 128 &&& n = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hi : i < 7
        · have : (128 : Nat).testBit i = false := by
            have : ∀ k : Fin 7, (128 : Nat).testBit k.val = false := by decide
            exact this ⟨i, hi⟩
          simp [this]
        · have : n.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn
              (show 2 ^ 7 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega)))
          simp [this]
      rw [show (256 : Nat) = 2 ^ 8 by decide]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_or, add_eq_or_of_and_zero 128 n hdisj, Nat.testBit_or]
      by_cases hi : i < 8
      · simp only [hi, decide_true, Bool.true_and]
        have hff : (0xffffff80 : Nat).testBit i = (128 : Nat).testBit i := by
          have : ∀ k : Fin 8, (0xffffff80 : Nat).testBit k.val = (128 : Nat).testBit k.val := by decide
          exact this ⟨i, hi⟩
        rw [hff, Bool.or_comm]
      · simp only [hi, decide_false, Bool.false_and]
        have hn0 : n.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn
            (show 2 ^ 7 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega)))
        have h128 : (128 : Nat).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 128 < 2 ^ 8)
            (show 2 ^ 8 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hn0, h128]
    exact hlow (rsi / 128) hdiv
  -- Execute prefix up to first store
  cases hst1 : Codec.store l s (rdi + 1) 1 (rsi % 128) with
  | error f =>
    apply execBlock_ret_err rfl rfl hsplit rfl
    dsimp only [codecBlock216, List.take]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 18]) = .ok (32, rsi, s)
      change Except.ok (32, rsi % Vex.bitMod 32, s) = _; rw [hmod32])]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_And32" [.tmp 19, .const 32 0x7f]) = .ok (32, rsi % 128, s)
      change Except.ok (32, rsi &&& 127, s) = _; rw [hand127])]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 0]) = .ok (64, rsi % 128, s)
      change Except.ok (64, (rsi % 128) % Vex.bitMod 32, s) = _; rw [hmod128_32])]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by show Vex.evalExpr .. = .ok (64, rsi / 2 ^ 7, s); rfl)]
    rw [execStmts_put_rip (by decide)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_Add64" [.tmp 33, .const 64 1]) = .ok (64, rdi + 1, s)
      change Except.ok (64, (rdi + 1) % Vex.bitMod 64, s) = _; rw [haddr])]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.get 64 8) = .ok (8, rsi % 128, s)
      change Except.ok (8, (rsi % 128) % 256, s) = _; rw [hmod128_256])]
    exact execStmts_store_err (by rfl) (by rfl) (Or.inl rfl) hst1
  | ok t =>
    dsimp only
    cases hst2 : Codec.store l t rdi 1 (128 + rsi / 128) with
    | error f =>
      apply execBlock_ret_err rfl rfl hsplit rfl
      dsimp only [codecBlock216, List.take]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 18]) = .ok (32, rsi, s)
        change Except.ok (32, rsi % Vex.bitMod 32, s) = _; rw [hmod32])]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_And32" [.tmp 19, .const 32 0x7f]) = .ok (32, rsi % 128, s)
        change Except.ok (32, rsi &&& 127, s) = _; rw [hand127])]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 0]) = .ok (64, rsi % 128, s)
        change Except.ok (64, (rsi % 128) % Vex.bitMod 32, s) = _; rw [hmod128_32])]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by show Vex.evalExpr .. = .ok (64, rsi / 2 ^ 7, s); rfl)]
      rw [execStmts_put_rip (by decide)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_Add64" [.tmp 33, .const 64 1]) = .ok (64, rdi + 1, s)
        change Except.ok (64, (rdi + 1) % Vex.bitMod 64, s) = _; rw [haddr])]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.get 64 8) = .ok (8, rsi % 128, s)
        change Except.ok (8, (rsi % 128) % 256, s) = _; rw [hmod128_256])]
      rw [execStmts_store (by rfl) (by rfl) (Or.inl rfl) hst1]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ t (.op "Iop_64to32" [.tmp 6]) = .ok (32, rsi / 128, t)
        change Except.ok (32, (rsi / 128) % Vex.bitMod 32, t) = _; rw [hdiv32])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ t (.op "Iop_32Uto64" [.tmp 11]) = .ok (64, (rsi / 128) ||| 0xffffff80, t)
        change Except.ok (64, ((rsi / 128) ||| 0xffffff80) % Vex.bitMod 32, t) = _; rw [hor_mod32])]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ t (.op "Iop_32Uto64" [.tmp 11]) = .ok (64, (rsi / 128) ||| 0xffffff80, t)
        change Except.ok (64, ((rsi / 128) ||| 0xffffff80) % Vex.bitMod 32, t) = _; rw [hor_mod32])]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put_rip (by decide)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ t (.get 16 8) = .ok (8, 128 + rsi / 128, t)
        change Except.ok (8, ((rsi / 128) ||| 0xffffff80) % 256, t) = _; rw [hor_low8])]
      exact execStmts_store_err (by rfl) (by rfl) (Or.inl rfl) hst2
    | ok u =>
      have hbody : Vex.execStmts .withMemory l codecBlock216.types (codecBlock216.statements.take 31)
          ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] s =
          .ok (.inl (⟨2, rcx, rdx, rsp, rsi % 128, rdi, r8, r9, 0x13, (rsi / 128) ||| 0xffffff80, 0, ccNdep, 0xf0⟩,
            [(39, 8, 128 + rsi / 128),
             (38, 64, (rsi / 128) ||| 0xffffff80),
             (37, 64, (rsi / 128) ||| 0xffffff80),
             (11, 32, (rsi / 128) ||| 0xffffff80),
             (35, 32, rsi / 128),
             (34, 8, rsi % 128),
             (32, 64, rdi + 1),
             (33, 64, rdi),
             (6, 64, rsi / 128),
             (22, 64, rsi % 128),
             (0, 32, rsi % 128),
             (19, 32, rsi),
             (18, 64, rsi)], u)) := by
        dsimp only [codecBlock216, List.take]
        rw [execStmts_mark (by decide) (by decide)]
        rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
        rw [execStmts_mark (by decide) (by decide)]
        rw [execStmts_wrTmp rfl rfl rfl (by
          show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 18]) = .ok (32, rsi, s)
          change Except.ok (32, rsi % Vex.bitMod 32, s) = _; rw [hmod32])]
        rw [execStmts_wrTmp rfl rfl rfl (by
          show Vex.evalExpr .withMemory l _ _ s (.op "Iop_And32" [.tmp 19, .const 32 0x7f]) = .ok (32, rsi % 128, s)
          change Except.ok (32, rsi &&& 127, s) = _; rw [hand127])]
        rw [execStmts_wrTmp rfl rfl rfl (by
          show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 0]) = .ok (64, rsi % 128, s)
          change Except.ok (64, (rsi % 128) % Vex.bitMod 32, s) = _; rw [hmod128_32])]
        rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
        rw [execStmts_mark (by decide) (by decide)]
        rw [execStmts_wrTmp rfl rfl rfl (by show Vex.evalExpr .. = .ok (64, rsi / 2 ^ 7, s); rfl)]
        rw [execStmts_put_rip (by decide)]; dsimp only
        rw [execStmts_mark (by decide) (by decide)]
        rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
        rw [execStmts_wrTmp rfl rfl rfl (by
          show Vex.evalExpr .withMemory l _ _ s (.op "Iop_Add64" [.tmp 33, .const 64 1]) = .ok (64, rdi + 1, s)
          change Except.ok (64, (rdi + 1) % Vex.bitMod 64, s) = _; rw [haddr])]
        rw [execStmts_wrTmp rfl rfl rfl (by
          show Vex.evalExpr .withMemory l _ _ s (.get 64 8) = .ok (8, rsi % 128, s)
          change Except.ok (8, (rsi % 128) % 256, s) = _; rw [hmod128_256])]
        rw [execStmts_store (by rfl) (by rfl) (Or.inl rfl) hst1]
        rw [execStmts_mark (by decide) (by decide)]
        rw [execStmts_wrTmp rfl rfl rfl (by
          show Vex.evalExpr .withMemory l _ _ t (.op "Iop_64to32" [.tmp 6]) = .ok (32, rsi / 128, t)
          change Except.ok (32, (rsi / 128) % Vex.bitMod 32, t) = _; rw [hdiv32])]
        rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
        rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
        rw [execStmts_wrTmp rfl rfl rfl (by
          show Vex.evalExpr .withMemory l _ _ t (.op "Iop_32Uto64" [.tmp 11]) = .ok (64, (rsi / 128) ||| 0xffffff80, t)
          change Except.ok (64, ((rsi / 128) ||| 0xffffff80) % Vex.bitMod 32, t) = _; rw [hor_mod32])]
        rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
        rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
        rw [execStmts_wrTmp rfl rfl rfl (by
          show Vex.evalExpr .withMemory l _ _ t (.op "Iop_32Uto64" [.tmp 11]) = .ok (64, (rsi / 128) ||| 0xffffff80, t)
          change Except.ok (64, ((rsi / 128) ||| 0xffffff80) % Vex.bitMod 32, t) = _; rw [hor_mod32])]
        rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
        rw [execStmts_put_rip (by decide)]; dsimp only
        rw [execStmts_mark (by decide) (by decide)]
        rw [execStmts_wrTmp rfl rfl rfl (by
          show Vex.evalExpr .withMemory l _ _ t (.get 16 8) = .ok (8, 128 + rsi / 128, t)
          change Except.ok (8, ((rsi / 128) ||| 0xffffff80) % 256, t) = _; rw [hor_low8])]
        rw [execStmts_store (by rfl) (by rfl) (Or.inl rfl) hst2]
        rw [execStmts_mark (by decide) (by decide)]
        rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
        rw [execStmts_put_rip (by decide)]; dsimp only
        rfl
      exact execBlock_ret_helper rfl rfl hsplit rfl hbody (by rfl)

/-- Exact agreement of real LibVEX `sqlite3PutVarint` execution with `Short.putSpec`
for ALL `x < 16384`, ALL caller states, and ALL layouts (including faults). -/
theorem vexPut_eq (x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384)
    (fuel : Nat) (enough : vexCodecShortBudget ≤ fuel) :
    mapVexCodecResult (Vex.invokeCodec vexCodecShortBlocks .put l x s fuel) =
      Short.putSpec x s l := by
  unfold vexCodecShortBudget at enough
  unfold Vex.invokeCodec Short.putSpec
  cases hl : l.valid with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Except.bind, bind, Codec.Entry.pc]
    obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, by omega⟩
    simp only [Vex.execute, find_c192, step_c192, Vex.initialCodec,
      show Codec.Entry.put ≠ Codec.Entry.get by decide, ↓reduceIte, Except.bind, bind]
    by_cases h1 : x.toNat < 128
    · have hle : x.toNat ≤ 127 := by omega
      simp only [h1, hle, decide_true, ↓reduceIte]
      obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
      have hmod256 : x.toNat % 256 = x.toNat := Nat.mod_eq_of_lt (by omega)
      simp only [Vex.execute, find_c248]
      have hstep := step_c248 l { rdi := l.buffer, rsi := x.toNat, rsp := l.rsp, ccOp := 8, ccDep1 := x.toNat, ccDep2 := 127, rip := 248 } s
      simp only [hmod256] at hstep
      cases hst : Codec.store l s l.buffer 1 x.toNat with
      | error f =>
        simp only [hst] at hstep ⊢
        rw [hstep]; rfl
      | ok t =>
        simp only [hst] at hstep ⊢
        rw [hstep]; rfl
    · have hgt : ¬(x.toNat ≤ 127) := by omega
      simp only [h1, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
      let g2 : Vex.Guest := { rdi := l.buffer, rsi := x.toNat, rsp := l.rsp, ccOp := 8, ccDep1 := x.toNat, ccDep2 := 127, rip := 198 }
      have hstep198 := step_c198 l g2 s (show g2.rsi ≤ 16383 by show x.toNat ≤ 16383; omega)
      simp only [g2] at hstep198
      simp only [Vex.execute, find_c198, hstep198, Except.bind, bind]
      obtain ⟨f3, rfl⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
      simp only [Vex.execute, find_c216]
      let g3 : Vex.Guest := { rdi := l.buffer, rsi := x.toNat, rsp := l.rsp, ccOp := 8, ccDep1 := x.toNat, ccDep2 := 16383, rip := 216 }
      have hstep := step_c216 l g3 s (layout_valid_buf1 l hl) hx
      cases hst1 : Codec.store l s (l.buffer + 1) 1 (x.toNat % 128) with
      | error f =>
        simp only [hst1, g3] at hstep ⊢
        rw [hstep]; rfl
      | ok t =>
        simp only [hst1, g3] at hstep ⊢
        cases hst2 : Codec.store l t l.buffer 1 (128 + x.toNat / 128) with
        | error f =>
          simp only [hst2] at hstep ⊢
          rw [hstep]; rfl
        | ok u =>
          simp only [hst2] at hstep ⊢
          rw [hstep]; rfl

/-! ## Short `get` step lemmas & main theorem -/

private theorem sext8to64_mod256 (a : Nat) (ha : a < 256) :
    (if a < 128 then a else Vex.bitMod 64 - 256 + a) % 256 = a := by
  by_cases h : a < 128
  · simp [h, Nat.mod_eq_of_lt ha]
  · simp only [h, ↓reduceIte]
    have h64 : Vex.bitMod 64 - 256 + a = a + (Vex.bitMod 64 / 256 - 1) * 256 := by
      unfold Vex.bitMod; omega
    rw [h64, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

private theorem bit7_test (a : Nat) (ha : a < 256) :
    ((a / 128) &&& 1) % 2 = if a < 128 then 0 else 1 := by
  by_cases h : a < 128
  · have : a / 128 = 0 := Nat.div_eq_of_lt h
    simp [h, this]
  · have : a / 128 = 1 := by omega
    simp [h, this]

private theorem step_c272 (l : Layout) (g : Vex.Guest) (s : State) :
    match Codec.load l s g.rdi with
    | .error f => Vex.execBlock .withMemory l codecBlock272 g s = .error (.mem f)
    | .ok (a, t) =>
      a < 256 →
      let sext := if a < 128 then a else Vex.bitMod 64 - 256 + a
      let pc' := if a < 128 then 543 else 292
      let g' : Vex.Guest := { g with rax := sext, rcx := g.rsi, rdx := 1, ccOp := 0x11, ccDep1 := a, ccDep2 := 0, rip := pc' }
      Vex.execBlock .withMemory l codecBlock272 g s = .ok (.next pc' g' t) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  cases hld : Codec.load l s rdi with
  | error f =>
    unfold Vex.execBlock
    have h1 : (codecBlock272.ipOffset == Vex.offRIP) = true := rfl
    have h2 : (codecBlock272.jumpKind == "Ijk_Ret") = false := rfl
    have h3 : (codecBlock272.jumpKind == "Ijk_Boring") = true := rfl
    have h4 : codecBlock272.next = .const 64 543 := rfl
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
      show (543 : Nat) < Vex.bitMod 64 by decide]
    dsimp only [codecBlock272]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp_err rfl rfl rfl (evalExpr_load8_err (by rfl) hld)]
    rfl
  | ok p =>
    rcases p with ⟨a, t⟩
    intro ha
    have hsext_al := sext8to64_mod256 a ha
    have ha_mod256 : a % 256 = a := Nat.mod_eq_of_lt ha
    have hbit7 := bit7_test a ha
    let sext := if a < 128 then a else Vex.bitMod 64 - 256 + a
    have h0 : Vex.execStmts .withMemory l codecBlock272.types codecBlock272.statements
          ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] s =
        if (if a < 128 then 0 else 1) == 1 then
          .ok (.inr (.next 292 ⟨sext, rsi, 1, rsp, rsi, rdi, r8, r9, 0x11, a, 0, ccNdep, 292⟩ t))
        else
          .ok (.inl (⟨sext, rsi, 1, rsp, rsi, rdi, r8, r9, 0x11, a, 0, ccNdep, 286⟩,
            [(9, 1, if a < 128 then 0 else 1),
             (20, 1, if a < 128 then 0 else 1),
             (14, 64, (a / 128) &&& 1),
             (18, 64, (a / 128) &&& 1),
             (19, 64, a / 128),
             (8, 64, a),
             (17, 64, a),
             (3, 8, a),
             (6, 64, rsi),
             (4, 64, sext),
             (16, 64, sext),
             (5, 8, a),
             (0, 64, rdi)], t)) := by
      dsimp only [codecBlock272]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (evalExpr_load8_ok (by rfl) hld)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ t (.get 16 8) = .ok (8, a, t)
        change Except.ok (8, sext % 256, t) = _; rw [hsext_al])]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ t (.op "Iop_8Uto64" [.tmp 3]) = .ok (64, a, t)
        change Except.ok (64, a % 256, t) = _; rw [ha_mod256])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put_rip (by decide)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by show Vex.evalExpr .. = .ok (64, a / 2 ^ 7, t); rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ t (.op "Iop_64to1" [.tmp 14]) = .ok (1, if a < 128 then 0 else 1, t)
        change Except.ok (1, ((a / 128) &&& 1) % 2, t) = _; rw [hbit7])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_exit (by decide) (by rfl)]
    unfold Vex.execBlock
    have h1 : (codecBlock272.ipOffset == Vex.offRIP) = true := rfl
    have h2 : (codecBlock272.jumpKind == "Ijk_Ret") = false := rfl
    have h3 : (codecBlock272.jumpKind == "Ijk_Boring") = true := rfl
    have h4 : codecBlock272.next = .const 64 543 := rfl
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
      show (543 : Nat) < Vex.bitMod 64 by decide, h0]
    by_cases h : a < 128 <;> simp [h, sext, Except.bind, bind]

private theorem step_c543 (l : Layout) (g : Vex.Guest) (s : State) :
    match Codec.store l s g.rcx 8 g.rax with
    | .error f => Vex.execBlock .withMemory l codecBlock543 g s = .error (.mem f)
    | .ok u =>
      Vex.execBlock .withMemory l codecBlock543 g s =
        .ok (.done { g with rax := g.rdx % Vex.bitMod 32, rip := 0x224 } u) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  dsimp only
  have hmod32 : (rdx % Vex.bitMod 32) % Vex.bitMod 32 = rdx % Vex.bitMod 32 := Nat.mod_mod _ _
  have hsplit : Vex.splitRetSuffix codecBlock543.statements =
      (codecBlock543.statements.take 10, some ⟨548, 1, 1, 2, 3, 8⟩) := rfl
  cases hst : Codec.store l s rcx 8 rax with
  | error f =>
    apply execBlock_ret_err rfl rfl hsplit rfl
    dsimp only [codecBlock543, List.take]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    exact execStmts_store_err (by rfl) (by rfl) (Or.inr rfl) hst
  | ok u =>
    have hbody : Vex.execStmts .withMemory l codecBlock543.types (codecBlock543.statements.take 10)
        ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] s =
        .ok (.inl (⟨rdx % Vex.bitMod 32, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, 0x224⟩,
          [(5, 64, rdx % Vex.bitMod 32), (6, 32, rdx % Vex.bitMod 32), (7, 64, rdx), (4, 64, rax), (0, 64, rcx)], u)) := by
      dsimp only [codecBlock543, List.take]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_store (by rfl) (by rfl) (Or.inr rfl) hst]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ u (.op "Iop_32Uto64" [.tmp 6]) = .ok (64, rdx % Vex.bitMod 32, u)
        change Except.ok (64, (rdx % Vex.bitMod 32) % Vex.bitMod 32, u) = _; rw [hmod32])]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put_rip (by decide)]; dsimp only
      rfl
    exact execBlock_ret_helper rfl rfl hsplit rfl hbody (by rfl)

private theorem step_c292 (l : Layout) (g : Vex.Guest) (s : State) (hbuf : g.rdi + 1 < Vex.bitMod 64) :
    match Codec.load l s (g.rdi + 1) with
    | .error f => Vex.execBlock .withMemory l codecBlock292 g s = .error (.mem f)
    | .ok (b, u) =>
      b < 128 →
      let g' : Vex.Guest := { g with rdx := b, rax := g.rax % 256, ccOp := 0x11, ccDep1 := b, ccDep2 := 0, rip := 552 }
      Vex.execBlock .withMemory l codecBlock292 g s = .ok (.next 552 g' u) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  have haddr : (rdi + 1) % Vex.bitMod 64 = rdi + 1 := Nat.mod_eq_of_lt hbuf
  cases hld : Codec.load l s (rdi + 1) with
  | error f =>
    unfold Vex.execBlock
    have h1 : (codecBlock292.ipOffset == Vex.offRIP) = true := rfl
    have h2 : (codecBlock292.jumpKind == "Ijk_Ret") = false := rfl
    have h3 : (codecBlock292.jumpKind == "Ijk_Boring") = true := rfl
    have h4 : codecBlock292.next = .const 64 552 := rfl
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
      show (552 : Nat) < Vex.bitMod 64 by decide]
    dsimp only [codecBlock292]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_Add64" [.tmp 5, .const 64 1]) = .ok (64, rdi + 1, s)
      change Except.ok (64, (rdi + 1) % Vex.bitMod 64, s) = _; rw [haddr])]
    rw [execStmts_wrTmp_err rfl rfl rfl (evalExpr_load8_err (by rfl) hld)]
    rfl
  | ok p =>
    rcases p with ⟨b, u⟩
    intro hb
    have hb32 : b % Vex.bitMod 32 = b := Nat.mod_eq_of_lt (by unfold Vex.bitMod; omega)
    have hb256 : b % 256 = b := Nat.mod_eq_of_lt (by omega)
    have hbdiv : b / 128 = 0 := Nat.div_eq_of_lt hb
    have hal256 : (rax % 256) % 256 = rax % 256 := Nat.mod_mod _ _
    have hal32 : (rax % 256) % Vex.bitMod 32 = rax % 256 := Nat.mod_eq_of_lt (by have := Nat.mod_lt rax (by decide : 0 < 256); unfold Vex.bitMod; omega)
    have h0 : Vex.execStmts .withMemory l codecBlock292.types codecBlock292.statements
          ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] s =
        .ok (.inl (⟨rax % 256, rcx, b, rsp, rsi, rdi, r8, r9, 0x11, b, 0, ccNdep, 0x12d⟩,
          [(13, 1, 0), (27, 1, 0), (18, 64, 0), (25, 64, 0), (26, 64, 0),
           (12, 64, b), (24, 64, b), (3, 8, b),
           (9, 64, rax % 256), (23, 64, rax % 256), (10, 32, rax % 256), (22, 32, rax % 256), (11, 8, rax % 256),
           (6, 64, b), (21, 64, b), (7, 32, b), (20, 32, b), (8, 8, b), (4, 64, rdi + 1), (5, 64, rdi)], u)) := by
      dsimp only [codecBlock292]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_Add64" [.tmp 5, .const 64 1]) = .ok (64, rdi + 1, s)
        change Except.ok (64, (rdi + 1) % Vex.bitMod 64, s) = _; rw [haddr])]
      rw [execStmts_wrTmp rfl rfl rfl (evalExpr_load8_ok (by rfl) hld)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ u (.op "Iop_8Sto32" [.tmp 8]) = .ok (32, b, u)
        change Except.ok (32, if b < 128 then b else Vex.bitMod 32 - 256 + b, u) = _; simp [hb])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ u (.op "Iop_32Uto64" [.tmp 7]) = .ok (64, b, u)
        change Except.ok (64, b % Vex.bitMod 32, u) = _; rw [hb32])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ u (.op "Iop_8Uto32" [.tmp 11]) = .ok (32, rax % 256, u)
        change Except.ok (32, (rax % 256) % 256, u) = _; rw [hal256])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ u (.op "Iop_32Uto64" [.tmp 10]) = .ok (64, rax % 256, u)
        change Except.ok (64, (rax % 256) % Vex.bitMod 32, u) = _; rw [hal32])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ u (.get 32 8) = .ok (8, b, u)
        change Except.ok (8, b % 256, u) = _; rw [hb256])]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ u (.op "Iop_8Uto64" [.tmp 3]) = .ok (64, b, u)
        change Except.ok (64, b % 256, u) = _; rw [hb256])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put_rip (by decide)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ u (.op "Iop_Shr64" [.tmp 12, .const 8 7]) = .ok (64, 0, u)
        change Except.ok (64, b / 128, u) = _; rw [hbdiv])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_exit (by decide) (by rfl)]
      rfl
    unfold Vex.execBlock
    have h1 : (codecBlock292.ipOffset == Vex.offRIP) = true := rfl
    have h2 : (codecBlock292.jumpKind == "Ijk_Ret") = false := rfl
    have h3 : (codecBlock292.jumpKind == "Ijk_Boring") = true := rfl
    have h4 : codecBlock292.next = .const 64 552 := rfl
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
      show (552 : Nat) < Vex.bitMod 64 by decide, h0]
    rfl

private theorem two_byte_combine (a b : Nat) (ha1 : 128 ≤ a) (ha2 : a < 256) (hb : b < 128) :
    ((a * 128) &&& 0x3f80) ||| b = (a - 128) * 128 + b := by
  have hmask : (a * 128) &&& 0x3f80 = (a - 128) * 128 := by
    have ha' : a = (a - 128) + 128 := by omega
    have hmul : a * 128 = (a - 128) * 128 + 16384 := by omega
    have h1 : (a * 128) &&& 0x3f80 = ((a * 128) % 16384) := by
      have hsub : a * 128 = (a - 128) * 128 + 16384 := hmul
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, show (16384 : Nat) = 2 ^ 14 by decide, Nat.testBit_mod_two_pow]
      by_cases hi7 : i < 7
      · have h0 : (a * 128).testBit i = false := by
          rw [show (128 : Nat) = 2 ^ 7 by decide, Nat.mul_comm, Nat.testBit_two_pow_mul]
          simp [show ¬(7 ≤ i) by omega]
        simp [h0]
      · by_cases hi14 : i < 14
        · have hm : (0x3f80 : Nat).testBit i = true := by
            have : ∀ k : Fin 7, (0x3f80 : Nat).testBit (k.val + 7) = true := by decide
            have heq : (i - 7) + 7 = i := by omega
            rw [← heq]; exact this ⟨i - 7, by omega⟩
          simp [hm, hi14]
        · have hm : (0x3f80 : Nat).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x3f80 < 2 ^ 14)
              (show 2 ^ 14 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hm, hi14]
    rw [h1, hmul, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmask]
  have hdisj : ((a - 128) * 128) &&& b = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 7
    · rw [show (128 : Nat) = 2 ^ 7 by decide, Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [show ¬(7 ≤ i) by omega]
    · have hb0 : b.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb
          (show 2 ^ 7 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hb0]
  exact (add_eq_or_of_and_zero _ _ hdisj).symm

private theorem step_c552 (l : Layout) (g : Vex.Guest) (s : State)
    (ha1 : 128 ≤ g.rax) (ha2 : g.rax < 256) (hb : g.rdx < 128) :
    let v := (g.rax - 128) * 128 + g.rdx
    match Codec.store l s g.rcx 8 v with
    | .error f => Vex.execBlock .withMemory l codecBlock552 g s = .error (.mem f)
    | .ok u =>
      Vex.execBlock .withMemory l codecBlock552 g s =
        .ok (.done { g with rdx := 2, rax := 2, ccOp := 0x13, ccDep1 := v, ccDep2 := 0, rip := 0x23c } u) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  dsimp only at ha1 ha2 hb ⊢
  let v := (rax - 128) * 128 + rdx
  have hv_lt32 : v < Vex.bitMod 32 := by unfold Vex.bitMod v; omega
  have hrax32 : rax % Vex.bitMod 32 = rax := Nat.mod_eq_of_lt (by unfold Vex.bitMod; omega)
  have hrdx32 : rdx % Vex.bitMod 32 = rdx := Nat.mod_eq_of_lt (by unfold Vex.bitMod; omega)
  have hshl64 : (rax * 128) % Vex.bitMod 64 = rax * 128 := Nat.mod_eq_of_lt (by unfold Vex.bitMod; omega)
  have hshl32 : (rax * 128) % Vex.bitMod 32 = rax * 128 := Nat.mod_eq_of_lt (by unfold Vex.bitMod; omega)
  have hand_lt32 : ((rax * 128) &&& 0x3f80) < Vex.bitMod 32 :=
    Nat.and_lt_two_pow _ (by decide : 0x3f80 < 2 ^ 32)
  have hand32 : ((rax * 128) &&& 0x3f80) % Vex.bitMod 32 = (rax * 128) &&& 0x3f80 :=
    Nat.mod_eq_of_lt hand_lt32
  have hcomb : ((rax * 128) &&& 0x3f80) ||| rdx = v := two_byte_combine rax rdx ha1 ha2 hb
  have hv32 : v % Vex.bitMod 32 = v := Nat.mod_eq_of_lt hv_lt32
  have hsplit552 : Vex.splitRetSuffix codecBlock552.statements =
      (codecBlock552.statements.take 30, some ⟨572, 1, 14, 15, 16, 46⟩) := rfl
  cases hst : Codec.store l s rcx 8 v with
  | error f =>
    apply execBlock_ret_err rfl rfl hsplit552 rfl
    dsimp only [codecBlock552, List.take]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 18]) = .ok (32, rax, s)
      change Except.ok (32, rax % Vex.bitMod 32, s) = _; rw [hrax32])]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 17]) = .ok (64, rax, s)
      change Except.ok (64, rax % Vex.bitMod 32, s) = _; rw [hrax32])]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_Shl64" [.tmp 19, .const 8 7]) = .ok (64, rax * 128, s)
      change Except.ok (64, (rax * 128) % Vex.bitMod 64, s) = _; rw [hshl64])]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 3]) = .ok (32, rax * 128, s)
      change Except.ok (32, (rax * 128) % Vex.bitMod 32, s) = _; rw [hshl32])]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 29]) = .ok (64, rax * 128, s)
      change Except.ok (64, (rax * 128) % Vex.bitMod 32, s) = _; rw [hshl32])]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 30]) = .ok (32, rax * 128, s)
      change Except.ok (32, (rax * 128) % Vex.bitMod 32, s) = _; rw [hshl32])]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 9]) = .ok (64, (rax * 128) &&& 0x3f80, s)
      change Except.ok (64, ((rax * 128) &&& 0x3f80) % Vex.bitMod 32, s) = _; rw [hand32])]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 34]) = .ok (32, (rax * 128) &&& 0x3f80, s)
      change Except.ok (32, ((rax * 128) &&& 0x3f80) % Vex.bitMod 32, s) = _; rw [hand32])]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 38]) = .ok (32, rdx, s)
      change Except.ok (32, rdx % Vex.bitMod 32, s) = _; rw [hrdx32])]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_Or32" [.tmp 35, .tmp 37]) = .ok (32, v, s)
      change Except.ok (32, ((rax * 128) &&& 0x3f80) ||| rdx, s) = _; rw [hcomb])]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 10]) = .ok (64, v, s)
      change Except.ok (64, v % Vex.bitMod 32, s) = _; rw [hv32])]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 10]) = .ok (64, v, s)
      change Except.ok (64, v % Vex.bitMod 32, s) = _; rw [hv32])]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put_rip (by decide)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    exact execStmts_store_err (by rfl) (by rfl) (Or.inr rfl) hst
  | ok u =>
    have hbody : Vex.execStmts .withMemory l codecBlock552.types (codecBlock552.statements.take 30)
        ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] s =
        .ok (.inl (⟨2, rcx, 2, rsp, rsi, rdi, r8, r9, 0x13, v, 0, ccNdep, 0x23c⟩,
          [(13, 64, rcx), (40, 64, v), (39, 64, v), (10, 32, v),
           (37, 32, rdx), (38, 64, rdx), (35, 32, (rax * 128) &&& 0x3f80),
           (34, 64, (rax * 128) &&& 0x3f80), (9, 32, (rax * 128) &&& 0x3f80),
           (31, 32, rax * 128), (30, 64, rax * 128), (29, 32, rax * 128),
           (3, 64, rax * 128), (19, 64, rax), (17, 32, rax), (18, 64, rax)], u)) := by
      dsimp only [codecBlock552, List.take]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 18]) = .ok (32, rax, s)
        change Except.ok (32, rax % Vex.bitMod 32, s) = _; rw [hrax32])]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 17]) = .ok (64, rax, s)
        change Except.ok (64, rax % Vex.bitMod 32, s) = _; rw [hrax32])]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_Shl64" [.tmp 19, .const 8 7]) = .ok (64, rax * 128, s)
        change Except.ok (64, (rax * 128) % Vex.bitMod 64, s) = _; rw [hshl64])]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 3]) = .ok (32, rax * 128, s)
        change Except.ok (32, (rax * 128) % Vex.bitMod 32, s) = _; rw [hshl32])]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 29]) = .ok (64, rax * 128, s)
        change Except.ok (64, (rax * 128) % Vex.bitMod 32, s) = _; rw [hshl32])]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 30]) = .ok (32, rax * 128, s)
        change Except.ok (32, (rax * 128) % Vex.bitMod 32, s) = _; rw [hshl32])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 9]) = .ok (64, (rax * 128) &&& 0x3f80, s)
        change Except.ok (64, ((rax * 128) &&& 0x3f80) % Vex.bitMod 32, s) = _; rw [hand32])]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 34]) = .ok (32, (rax * 128) &&& 0x3f80, s)
        change Except.ok (32, ((rax * 128) &&& 0x3f80) % Vex.bitMod 32, s) = _; rw [hand32])]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_64to32" [.tmp 38]) = .ok (32, rdx, s)
        change Except.ok (32, rdx % Vex.bitMod 32, s) = _; rw [hrdx32])]
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_Or32" [.tmp 35, .tmp 37]) = .ok (32, v, s)
        change Except.ok (32, ((rax * 128) &&& 0x3f80) ||| rdx, s) = _; rw [hcomb])]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 10]) = .ok (64, v, s)
        change Except.ok (64, v % Vex.bitMod 32, s) = _; rw [hv32])]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_wrTmp rfl rfl rfl (by
        show Vex.evalExpr .withMemory l _ _ s (.op "Iop_32Uto64" [.tmp 10]) = .ok (64, v, s)
        change Except.ok (64, v % Vex.bitMod 32, s) = _; rw [hv32])]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put_rip (by decide)]; dsimp only
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
      rw [execStmts_store (by rfl) (by rfl) (Or.inr rfl) hst]
      rw [execStmts_mark (by decide) (by decide)]
      rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
      rw [execStmts_put_rip (by decide)]; dsimp only
      rfl
    exact execBlock_ret_helper rfl rfl hsplit552 rfl hbody (by rfl)

/-- Exact agreement of real LibVEX `sqlite3GetVarint` execution with `Short.getSpec`
for ALL `shortInput s l` caller states and ALL layouts (including noncanonical pairs,
uninitialized reads, and bounds faults). -/
theorem vexGet_eq (s : State) (l : Layout) (hs : Short.shortInput s l)
    (fuel : Nat) (enough : vexCodecShortBudget ≤ fuel) :
    mapVexCodecResult (Vex.invokeCodec vexCodecShortBlocks .get l 0 s fuel) =
      Short.getSpec s l := by
  unfold vexCodecShortBudget at enough
  unfold Vex.invokeCodec Short.getSpec
  cases hl : l.valid with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Except.bind, bind, Codec.Entry.pc]
    obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, by omega⟩
    simp only [Vex.execute, find_c272]
    have hstep1 := step_c272 l (Vex.initialCodec .get l 0) s
    cases hld1 : Codec.load l s l.buffer with
    | error f =>
      simp only [Vex.initialCodec, hld1, ↓reduceIte] at hstep1 ⊢
      rw [hstep1]; rfl
    | ok p =>
      rcases p with ⟨a, t⟩
      obtain ⟨ba, hba, rfl, htbase, htbytes⟩ := load_implies_byteAt hld1
      have ha256 : ba.toNat < 256 := ba.toBitVec.isLt
      simp only [Vex.initialCodec, hld1, ↓reduceIte] at hstep1 ⊢
      have hstep1' := hstep1 ha256
      simp only [hstep1', Except.bind, bind]
      by_cases ha128 : ba.toNat < 128
      · simp only [ha128, ↓reduceIte]
        obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
        simp only [Vex.execute, find_c543]
        have hstep2 := step_c543 l
          { rdi := l.buffer, rsi := l.result, rsp := l.rsp, rax := ba.toNat, rcx := l.result, rdx := 1,
            ccOp := 0x11, ccDep1 := ba.toNat, ccDep2 := 0, rip := 543 } t
        cases hst : Codec.store l t l.result 8 ba.toNat with
        | error f =>
          simp only [hst] at hstep2 ⊢
          rw [hstep2]; rfl
        | ok u =>
          simp only [hst] at hstep2 ⊢
          rw [hstep2]; rfl
      · simp only [ha128, ↓reduceIte]
        obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
        simp only [Vex.execute, find_c292]
        have hstep2 := step_c292 l
          { rdi := l.buffer, rsi := l.result, rsp := l.rsp,
            rax := Vex.bitMod 64 - 256 + ba.toNat, rcx := l.result, rdx := 1,
            ccOp := 0x11, ccDep1 := ba.toNat, ccDep2 := 0, rip := 292 }
          t (layout_valid_buf1 l hl)
        cases hld2 : Codec.load l t (l.buffer + 1) with
        | error f =>
          simp only [hld2] at hstep2 ⊢
          rw [hstep2]; rfl
        | ok q =>
          rcases q with ⟨b, u⟩
          obtain ⟨bb, hbb, rfl, _, _⟩ := load_implies_byteAt hld2
          have hbb_s : Short.byteAt? s (l.buffer + 1) = some bb := by
            unfold Short.byteAt? at hbb ⊢
            rw [htbase, htbytes] at hbb
            exact hbb
          have hb128 : bb.toNat < 128 := by
            rcases hs ba bb hba hbb_s with hlt | hlt
            · exact absurd hlt ha128
            · exact hlt
          simp only [hld2] at hstep2 ⊢
          have hstep2' := hstep2 hb128
          simp only [hstep2', Except.bind, bind]
          obtain ⟨f3, rfl⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
          simp only [Vex.execute, find_c552]
          have hsext_al : (Vex.bitMod 64 - 256 + ba.toNat) % 256 = ba.toNat := by
            have := sext8to64_mod256 ba.toNat ha256
            simpa [ha128] using this
          simp only [hsext_al]
          let g3 : Vex.Guest := { rdi := l.buffer, rsi := l.result, rsp := l.rsp, rax := ba.toNat, rcx := l.result, rdx := bb.toNat, ccOp := 0x11, ccDep1 := bb.toNat, ccDep2 := 0, rip := 552 }
          have hstep3 := step_c552 l g3 u (show 128 ≤ ba.toNat by omega) ha256 hb128
          cases hst : Codec.store l u l.result 8 ((ba.toNat - 128) * 128 + bb.toNat) with
          | error f =>
            simp only [hst, g3] at hstep3 ⊢
            rw [hstep3]; rfl
          | ok v =>
            simp only [hst, g3] at hstep3 ⊢
            rw [hstep3]; rfl

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
