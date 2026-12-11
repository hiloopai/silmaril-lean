module

public import Silmaril.Machine.Ghidra.Varint.Count
public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Fuel
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture

/-! # Direct execution proof for the real LibVEX `sqlite3VarintLen` IRSB fixture -/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint (groups measured)
open Silmaril.Machine.Ghidra.Varint.Codec (Layout State)
open Silmaril.Machine.Ghidra.Varint.Monotonicity (Tick scan)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture

/-- At most 11 IRSB blocks execute for any 64-bit input: entry (`0`), first loop
block (`11`), eight body iterations (`16`), and return (`25`). -/
@[expose] def vexLengthBudget : Nat := 12

/-! ## Reusable `Vex.execStmts` / `Vex.execBlock` step lemmas -/

theorem execStmts_mark {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {addr len : Nat} {rest : List Vex.Raw.Stmt} {g : Vex.Guest} {env : Vex.TempEnv} {s : State}
    (hlen : 0 < len ∧ len ≤ 15) (haddr : addr + len < Vex.bitMod 64) :
    Vex.execStmts mode l types (.mark addr len 0 :: rest) g env s =
      Vex.execStmts mode l types rest g env s := by
  simp only [Vex.execStmts, bne_self_eq_false, Bool.false_or]
  have h1 : (len == 0) = false := beq_false_of_ne (by omega)
  have h2 : decide (len > 15) = false := decide_eq_false (by omega)
  have h3 : decide (addr + len ≥ Vex.bitMod 64) = false := decide_eq_false (by omega)
  simp [h1, h2, h3]

theorem execStmts_wrTmp {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {id w v : Nat} {expr : Vex.Raw.Expr} {rest : List Vex.Raw.Stmt}
    {g : Vex.Guest} {env : Vex.TempEnv} {s s' : State}
    (ht : types[id]? = some w) (hw : Vex.validWidth w = true)
    (hfresh : (env.find? (·.1 == id)).isSome = false)
    (heval : Vex.evalExpr mode l g env s expr = .ok (w, v, s')) :
    Vex.execStmts mode l types (.wrTmp id expr :: rest) g env s =
      Vex.execStmts mode l types rest g ((id, w, v) :: env) s' := by
  simp [Vex.execStmts, ht, hw, hfresh, heval, Except.bind, bind]

theorem execStmts_put_rip {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {v : Nat} {rest : List Vex.Raw.Stmt} {g : Vex.Guest} {env : Vex.TempEnv} {s : State}
    (hv : v < Vex.bitMod 64) :
    Vex.execStmts mode l types (.put 184 (.const 64 v) :: rest) g env s =
      Vex.execStmts mode l types rest { g with rip := v } env s := by
  simp [Vex.execStmts, Vex.offRIP, hv]

theorem execStmts_put {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {offset w v : Nat} {expr : Vex.Raw.Expr} {rest : List Vex.Raw.Stmt}
    {g g' : Vex.Guest} {env : Vex.TempEnv} {s s' : State}
    (hnotRip : offset ≠ Vex.offRIP)
    (heval : Vex.evalExpr mode l g env s expr = .ok (w, v, s'))
    (hwr : g.write offset w v = .ok g') :
    Vex.execStmts mode l types (.put offset expr :: rest) g env s =
      Vex.execStmts mode l types rest g' env s' := by
  simp [Vex.execStmts, beq_false_of_ne hnotRip, heval, hwr, Except.bind, bind]

theorem execStmts_store {l : Layout} {types : List Nat}
    {addrExpr valExpr : Vex.Raw.Expr} {addr vw val : Nat}
    {rest : List Vex.Raw.Stmt} {g : Vex.Guest} {env : Vex.TempEnv} {s c1 c2 c3 : State}
    (ha : Vex.evalExpr .withMemory l g env s addrExpr = .ok (64, addr, c1))
    (hv : Vex.evalExpr .withMemory l g env c1 valExpr = .ok (vw, val, c2))
    (hvw : vw = 8 ∨ vw = 64)
    (hst : Silmaril.Machine.Ghidra.Varint.Codec.store l c2 addr (vw / 8) val = .ok c3) :
    Vex.execStmts .withMemory l types (.store .le addrExpr valExpr :: rest) g env s =
      Vex.execStmts .withMemory l types rest g env c3 := by
  rcases hvw with rfl | rfl <;>
    simp [Vex.execStmts, ha, hv, hst, Except.bind, bind]

theorem execStmts_store_err {l : Layout} {types : List Nat}
    {addrExpr valExpr : Vex.Raw.Expr} {addr vw val : Nat}
    {rest : List Vex.Raw.Stmt} {g : Vex.Guest} {env : Vex.TempEnv} {s c1 c2 : State}
    {f : Silmaril.Machine.Ghidra.Varint.Codec.Fault}
    (ha : Vex.evalExpr .withMemory l g env s addrExpr = .ok (64, addr, c1))
    (hv : Vex.evalExpr .withMemory l g env c1 valExpr = .ok (vw, val, c2))
    (hvw : vw = 8 ∨ vw = 64)
    (hst : Silmaril.Machine.Ghidra.Varint.Codec.store l c2 addr (vw / 8) val = .error f) :
    Vex.execStmts .withMemory l types (.store .le addrExpr valExpr :: rest) g env s =
      .error (.mem f) := by
  rcases hvw with rfl | rfl <;>
    simp [Vex.execStmts, ha, hv, hst, Except.bind, bind]

theorem execStmts_exit {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {guard : Vex.Raw.Expr} {target gv : Nat} {g : Vex.Guest} {env : Vex.TempEnv} {s s' : State}
    (ht : target < Vex.bitMod 64)
    (heval : Vex.evalExpr mode l g env s guard = .ok (1, gv, s')) :
    Vex.execStmts mode l types [.exit guard target "Ijk_Boring" 184] g env s =
      if gv == 1 then .ok (.inr (.next target { g with rip := target } s'))
      else .ok (.inl (g, env, s')) := by
  simp [Vex.execStmts, Vex.offRIP, ht, heval, Except.bind, bind]

@[expose] def isExitStmt : Vex.Raw.Stmt → Bool
  | .exit .. => true
  | _ => false

theorem execStmts_append {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {xs ys : List Vex.Raw.Stmt} {g g' : Vex.Guest} {env env' : Vex.TempEnv} {s s' : State}
    (hnoExit : xs.all (fun st => !isExitStmt st) = true)
    (hxs : Vex.execStmts mode l types xs g env s = .ok (.inl (g', env', s'))) :
    Vex.execStmts mode l types (xs ++ ys) g env s =
      Vex.execStmts mode l types ys g' env' s' := by
  induction xs generalizing g env s with
  | nil =>
    simp only [Vex.execStmts, Except.ok.injEq, Sum.inl.injEq, Prod.mk.injEq] at hxs
    rcases hxs with ⟨rfl, rfl, rfl⟩
    rfl
  | cons x rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hnoExit
    rcases hnoExit with ⟨hxne, hrest⟩
    cases x with
    | mark addr len delta =>
      simp only [List.cons_append, Vex.execStmts] at hxs ⊢
      by_cases hbad : (delta != 0 || len == 0 || decide (len > 15) || decide (addr + len ≥ Vex.bitMod 64)) = true
      · simp [hbad, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hxs
      · simp only [hbad] at hxs ⊢
        exact ih hrest hxs
    | wrTmp id expr =>
      simp only [List.cons_append, Vex.execStmts] at hxs ⊢
      cases ht : types[id]? with
      | none => simp [ht, throw, throwThe, MonadExceptOf.throw] at hxs
      | some declW =>
        simp only [ht] at hxs ⊢
        cases hw : Vex.validWidth declW with
        | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hxs
        | true =>
          simp only [hw, ↓reduceIte] at hxs ⊢
          cases hfr : (env.find? (·.1 == id)).isSome with
          | true => simp [hfr, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hxs
          | false =>
            simp only [hfr, Bool.false_eq_true, ↓reduceIte] at hxs ⊢
            cases hev : Vex.evalExpr mode l g env s expr with
            | error e => simp [hev, Except.bind, bind] at hxs
            | ok r =>
              rcases r with ⟨w, v, c'⟩
              simp only [hev, Except.bind, bind] at hxs ⊢
              cases hweq : (w == declW) with
              | false => simp [hweq, throw, throwThe, MonadExceptOf.throw] at hxs
              | true =>
                simp only [hweq, ↓reduceIte] at hxs ⊢
                exact ih hrest hxs
    | put offset expr =>
      simp only [List.cons_append, Vex.execStmts] at hxs ⊢
      cases hrip : (offset == Vex.offRIP) with
      | true =>
        simp only [hrip, ↓reduceIte] at hxs ⊢
        cases expr with
        | const w v =>
          by_cases hw64 : w = 64
          · subst hw64
            by_cases hlt : v < Vex.bitMod 64
            · simp only [hlt, ↓reduceIte] at hxs ⊢
              exact ih hrest hxs
            · simp [hlt, throw, throwThe, MonadExceptOf.throw] at hxs
          · cases w with
            | zero => simp [throw, throwThe, MonadExceptOf.throw] at hxs
            | succ w' =>
              match w', hw64 with
              | 63, h => exact absurd rfl h
              | w', _ =>
                cases w' with
                | zero => simp [throw, throwThe, MonadExceptOf.throw] at hxs
                | succ _ => simp_all [throw, throwThe, MonadExceptOf.throw]
        | _ => simp [throw, throwThe, MonadExceptOf.throw] at hxs
      | false =>
        simp only [hrip, Bool.false_eq_true, ↓reduceIte] at hxs ⊢
        cases hev : Vex.evalExpr mode l g env s expr with
        | error e => simp [hev, Except.bind, bind] at hxs
        | ok r =>
          rcases r with ⟨w, v, c'⟩
          simp only [hev, Except.bind, bind] at hxs ⊢
          cases hwr : g.write offset w v with
          | error e => simp [hwr] at hxs
          | ok g1 =>
            simp only [hwr] at hxs ⊢
            exact ih hrest hxs
    | store endian addr val =>
      simp only [List.cons_append, Vex.execStmts] at hxs ⊢
      cases hend : (endian == .le) with
      | false => simp [hend, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hxs
      | true =>
        simp only [hend, ↓reduceIte] at hxs ⊢
        cases hm : (mode == .withMemory) with
        | false => simp [hm, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hxs
        | true =>
          simp only [hm, ↓reduceIte] at hxs ⊢
          cases ha : Vex.evalExpr mode l g env s addr with
          | error e => simp [ha, Except.bind, bind] at hxs
          | ok r1 =>
            rcases r1 with ⟨aw, av, c1⟩
            simp only [ha, Except.bind, bind] at hxs ⊢
            cases haw : (aw == 64) with
            | false => simp [haw, throw, throwThe, MonadExceptOf.throw] at hxs
            | true =>
              simp only [haw, ↓reduceIte] at hxs ⊢
              cases hv : Vex.evalExpr mode l g env c1 val with
              | error e => simp [hv] at hxs
              | ok r2 =>
                rcases r2 with ⟨vw, vv, c2⟩
                simp only [hv] at hxs ⊢
                cases hvw : (vw == 8 || vw == 64) with
                | false => simp [hvw, throw, throwThe, MonadExceptOf.throw] at hxs
                | true =>
                  simp only [hvw, ↓reduceIte] at hxs ⊢
                  cases hst : Silmaril.Machine.Ghidra.Varint.Codec.store l c2 av (vw / 8) vv with
                  | error f => simp [hst] at hxs
                  | ok c3 =>
                    simp only [hst] at hxs ⊢
                    exact ih hrest hxs
    | exit _ _ _ _ => simp [isExitStmt] at hxne
    | abiHint _ _ _ => simp [Vex.execStmts] at hxs
    | «opaque» _ _ => simp [Vex.execStmts] at hxs

/-! ## Direct step proofs for the 5 real LibVEX `length` IRSBs -/

private theorem find_block0 : vexLengthBlocks.find? (·.address == 0) = some lengthBlock0 := rfl
private theorem find_block11 : vexLengthBlocks.find? (·.address == 11) = some lengthBlock11 := rfl
private theorem find_block16 : vexLengthBlocks.find? (·.address == 16) = some lengthBlock16 := rfl
private theorem find_block25 : vexLengthBlocks.find? (·.address == 25) = some lengthBlock25 := rfl
private theorem find_block32 : vexLengthBlocks.find? (·.address == 32) = some lengthBlock32 := rfl

private theorem evalCCall_condZ_shrQ (d1 d2 nd : Nat) (hd1 : d1 < Vex.bitMod 64) :
    Vex.evalCCall "amd64g_calculate_condition" 64
      [(64, 4), (64, 0x24), (64, d1), (64, d2), (64, nd)] =
      .ok (64, if d1 == 0 then 1 else 0) := by
  simp only [Vex.evalCCall, Vex.evalFlags, Vex.evalCondCode,
    Vex.ccOpCopy, Vex.ccOpSubQ, Vex.ccOpLogicB, Vex.ccOpLogicL, Vex.ccOpShrQ,
    Vex.condO, Vex.condNO, Vex.condB, Vex.condNB, Vex.condZ,
    Nat.mod_eq_of_lt hd1, Except.bind, bind, pure, Except.pure]
  rfl

private theorem step_block0 (g : Vex.Guest) (hg : g.rdi < Vex.bitMod 64) :
    let d1 := g.rdi / 128
    let d2 := g.rdi / 64
    let g' : Vex.Guest := { g with ccOp := 0x24, ccDep1 := d1, ccDep2 := d2, rdi := d1, rax := 1, rip := if d1 == 0 then 32 else 11 }
    Vex.execBlock .regOnly {} lengthBlock0 g {} = .ok (.next (if d1 == 0 then 32 else 11) g' {}) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  have hd1 : rdi / 128 < Vex.bitMod 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hg
  let gMid : Vex.Guest := ⟨1, rcx, rdx, rsp, rsi, rdi / 128, r8, r9, 0x24, rdi / 128, rdi / 64, ccNdep, 9⟩
  let gEx : Vex.Guest := ⟨1, rcx, rdx, rsp, rsi, rdi / 128, r8, r9, 0x24, rdi / 128, rdi / 64, ccNdep, 32⟩
  have h0 : Vex.execStmts .regOnly {} lengthBlock0.types lengthBlock0.statements
        ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] {} =
      if (if rdi / 128 == 0 then 1 else 0) % 2 == 1 then
        .ok (.inr (.next 32 gEx {}))
      else
        .ok (.inl (gMid,
          [(17, 1, (if rdi / 128 == 0 then 1 else 0) % 2),
           (22, 64, if rdi / 128 == 0 then 1 else 0),
           (21, 64, ccNdep),
           (7, 64, rdi / 64),
           (3, 64, rdi / 128),
           (0, 64, rdi)], {})) := by
    dsimp only [lengthBlock0]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by show Vex.evalExpr .. = .ok (64, rdi / 2 ^ 7, {}); rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by show Vex.evalExpr .. = .ok (64, rdi / 2 ^ 6, {}); rfl)]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put_rip (by decide)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .regOnly {} _ _ {} (.ccall "amd64g_calculate_condition" 64 _) =
        .ok (64, if rdi / 128 == 0 then 1 else 0, ({} : State))
      change (Vex.evalCCall "amd64g_calculate_condition" 64
        [(64, 4), (64, 0x24), (64, rdi / 128), (64, rdi / 64), (64, ccNdep)] >>=
        fun (w, v) => .ok (w, v, ({} : State))) = _
      rw [evalCCall_condZ_shrQ _ _ _ hd1]; rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_exit (by decide) (by rfl)]
  unfold Vex.execBlock
  have h1 : (lengthBlock0.ipOffset == Vex.offRIP) = true := rfl
  have h2 : (lengthBlock0.jumpKind == "Ijk_Ret") = false := rfl
  have h3 : (lengthBlock0.jumpKind == "Ijk_Boring") = true := rfl
  have h4 : lengthBlock0.next = .const 64 11 := rfl
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
    show (11 : Nat) < Vex.bitMod 64 by decide, h0]
  cases (rdi / 128 == 0) <;> rfl

private theorem step_block11 (g : Vex.Guest) (hg : g.rdi < Vex.bitMod 64) :
    let d1 := g.rdi / 128
    let d2 := g.rdi / 64
    let rax' := (g.rax % Vex.bitMod 32 + 1) % Vex.bitMod 32
    let g' : Vex.Guest := { g with rax := rax', ccOp := 0x24, ccDep1 := d1, ccDep2 := d2, rdi := d1, rip := if d1 == 0 then 25 else 16 }
    Vex.execBlock .regOnly {} lengthBlock11 g {} = .ok (.next (if d1 == 0 then 25 else 16) g' {}) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  have hd1 : rdi / 128 < Vex.bitMod 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hg
  let rax' := (rax % Vex.bitMod 32 + 1) % Vex.bitMod 32
  have hrax32 : rax' % Vex.bitMod 32 = rax' := Nat.mod_mod _ _
  let gMid : Vex.Guest := ⟨rax', rcx, rdx, rsp, rsi, rdi / 128, r8, r9, 0x24, rdi / 128, rdi / 64, ccNdep, 0x17⟩
  let gEx : Vex.Guest := ⟨rax', rcx, rdx, rsp, rsi, rdi / 128, r8, r9, 0x24, rdi / 128, rdi / 64, ccNdep, 25⟩
  have h0 : Vex.execStmts .regOnly {} lengthBlock11.types lengthBlock11.statements
        ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] {} =
      if (if rdi / 128 == 0 then 1 else 0) % 2 == 1 then
        .ok (.inr (.next 25 gEx {}))
      else
        .ok (.inl (gMid,
          [(30, 1, (if rdi / 128 == 0 then 1 else 0) % 2),
           (35, 64, if rdi / 128 == 0 then 1 else 0),
           (34, 64, ccNdep),
           (21, 64, rdi / 64),
           (7, 64, rdi / 128),
           (4, 64, rdi),
           (20, 64, rax'),
           (1, 32, rax'),
           (16, 32, rax % Vex.bitMod 32),
           (14, 64, rax)], {})) := by
    dsimp only [lengthBlock11]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .regOnly {} _ _ {} (.op "Iop_32Uto64" [.tmp 1]) = .ok (64, rax', ({} : State))
      change Except.ok (64, rax' % Vex.bitMod 32, ({} : State)) = .ok (64, rax', ({} : State))
      rw [hrax32])]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put_rip (by decide)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .regOnly {} _ _ {} (.ccall "amd64g_calculate_condition" 64 _) =
        .ok (64, if rdi / 128 == 0 then 1 else 0, ({} : State))
      change (Vex.evalCCall "amd64g_calculate_condition" 64
        [(64, 4), (64, 0x24), (64, rdi / 128), (64, rdi / 64), (64, ccNdep)] >>=
        fun (w, v) => .ok (w, v, ({} : State))) = _
      rw [evalCCall_condZ_shrQ _ _ _ hd1]; rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_exit (by decide) (by rfl)]
  unfold Vex.execBlock
  have h1 : (lengthBlock11.ipOffset == Vex.offRIP) = true := rfl
  have h2 : (lengthBlock11.jumpKind == "Ijk_Ret") = false := rfl
  have h3 : (lengthBlock11.jumpKind == "Ijk_Boring") = true := rfl
  have h4 : lengthBlock11.next = .const 64 16 := rfl
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
    show (16 : Nat) < Vex.bitMod 64 by decide, h0]
  cases (rdi / 128 == 0) <;> rfl

private theorem step_block16 (g : Vex.Guest) (hg : g.rdi < Vex.bitMod 64) :
    let d1 := g.rdi / 128
    let d2 := g.rdi / 64
    let rax' := (g.rax % Vex.bitMod 32 + 1) % Vex.bitMod 32
    let g' : Vex.Guest := { g with rax := rax', ccOp := 0x24, ccDep1 := d1, ccDep2 := d2, rdi := d1, rip := if d1 == 0 then 25 else 16 }
    Vex.execBlock .regOnly {} lengthBlock16 g {} = .ok (.next (if d1 == 0 then 25 else 16) g' {}) := by
  cases g with
  | mk rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip =>
  have hd1 : rdi / 128 < Vex.bitMod 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hg
  let rax' := (rax % Vex.bitMod 32 + 1) % Vex.bitMod 32
  have hrax32 : rax' % Vex.bitMod 32 = rax' := Nat.mod_mod _ _
  let gMid : Vex.Guest := ⟨rax', rcx, rdx, rsp, rsi, rdi / 128, r8, r9, 0x24, rdi / 128, rdi / 64, ccNdep, 0x17⟩
  let gEx : Vex.Guest := ⟨rax', rcx, rdx, rsp, rsi, rdi / 128, r8, r9, 0x24, rdi / 128, rdi / 64, ccNdep, 25⟩
  have h0 : Vex.execStmts .regOnly {} lengthBlock16.types lengthBlock16.statements
        ⟨rax, rcx, rdx, rsp, rsi, rdi, r8, r9, ccOp, ccDep1, ccDep2, ccNdep, rip⟩ [] {} =
      if (if rdi / 128 == 0 then 1 else 0) % 2 == 1 then
        .ok (.inr (.next 25 gEx {}))
      else
        .ok (.inl (gMid,
          [(24, 1, (if rdi / 128 == 0 then 1 else 0) % 2),
           (29, 64, if rdi / 128 == 0 then 1 else 0),
           (28, 64, ccNdep),
           (15, 64, rdi / 64),
           (6, 64, rdi / 128),
           (3, 64, rdi),
           (14, 64, rax'),
           (0, 32, rax'),
           (10, 32, rax % Vex.bitMod 32),
           (11, 64, rax)], {})) := by
    dsimp only [lengthBlock16]
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .regOnly {} _ _ {} (.op "Iop_32Uto64" [.tmp 0]) = .ok (64, rax', ({} : State))
      change Except.ok (64, rax' % Vex.bitMod 32, ({} : State)) = .ok (64, rax', ({} : State))
      rw [hrax32])]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put (by decide) (by rfl) (by rfl)]; dsimp only
    rw [execStmts_put_rip (by decide)]; dsimp only
    rw [execStmts_mark (by decide) (by decide)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by
      show Vex.evalExpr .regOnly {} _ _ {} (.ccall "amd64g_calculate_condition" 64 _) =
        .ok (64, if rdi / 128 == 0 then 1 else 0, ({} : State))
      change (Vex.evalCCall "amd64g_calculate_condition" 64
        [(64, 4), (64, 0x24), (64, rdi / 128), (64, rdi / 64), (64, ccNdep)] >>=
        fun (w, v) => .ok (w, v, ({} : State))) = _
      rw [evalCCall_condZ_shrQ _ _ _ hd1]; rfl)]
    rw [execStmts_wrTmp rfl rfl rfl (by rfl)]
    rw [execStmts_exit (by decide) (by rfl)]
  unfold Vex.execBlock
  have h1 : (lengthBlock16.ipOffset == Vex.offRIP) = true := rfl
  have h2 : (lengthBlock16.jumpKind == "Ijk_Ret") = false := rfl
  have h3 : (lengthBlock16.jumpKind == "Ijk_Boring") = true := rfl
  have h4 : lengthBlock16.next = .const 64 16 := rfl
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
    show (16 : Nat) < Vex.bitMod 64 by decide, h0]
  cases (rdi / 128 == 0) <;> rfl

private theorem step_block25 (g : Vex.Guest) :
    Vex.execBlock .regOnly {} lengthBlock25 g {} = .ok (.done g {}) := rfl

private theorem step_block32 (g : Vex.Guest) :
    Vex.execBlock .regOnly {} lengthBlock32 g {} = .ok (.done g {}) := rfl

private theorem vex_loop (k : Nat) :
    ∀ (fuel : Nat) (g : Vex.Guest),
      k + 1 ≤ fuel →
      1 ≤ k →
      g.rdi < 128 ^ k →
      g.rdi < Vex.bitMod 64 →
      g.rax + k < Vex.bitMod 32 →
      ∃ final, Vex.execute .regOnly vexLengthBlocks {} fuel 16 g {} = .ok (final, {}) ∧
        final.rdi = 0 ∧ final.rax = g.rax + groups k g.rdi := by
  induction k with
  | zero => intro _ _ _ h1; omega
  | succ k ih =>
    intro fuel g hfuel _ hlt h64 hrax
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [Vex.execute, find_block16, step_block16 g h64, Except.bind, bind]
      have hrax_mod : (g.rax % Vex.bitMod 32 + 1) % Vex.bitMod 32 = g.rax + 1 := by
        have hlt1 : g.rax < Vex.bitMod 32 := by omega
        have hlt2 : g.rax + 1 < Vex.bitMod 32 := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
      by_cases hsmall : g.rdi < 128
      · have hdiv0 : g.rdi / 128 = 0 := Nat.div_eq_of_lt hsmall
        simp only [hdiv0, beq_self_eq_true, ↓reduceIte, hrax_mod]
        cases fuel with
        | zero => omega
        | succ fuel' =>
          simp only [Vex.execute, find_block25, step_block25, groups, hsmall, ↓reduceIte,
            Except.bind, bind, pure, Except.pure]
          exact ⟨_, rfl, rfl, rfl⟩
      · have hdiv_pos : g.rdi / 128 ≠ 0 := by omega
        have hbeq : (g.rdi / 128 == 0) = false := beq_false_of_ne hdiv_pos
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hrax_mod]
        have hk_pos : 1 ≤ k := by
          cases k with
          | zero => simp at hlt; omega
          | succ _ => omega
        have hdiv_lt : g.rdi / 128 < 128 ^ k := by
          have : 128 ^ (k + 1) = 128 ^ k * 128 := Nat.pow_succ 128 k
          omega
        have hdiv_64 : g.rdi / 128 < Vex.bitMod 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h64
        let gNext : Vex.Guest := { g with rax := g.rax + 1, ccOp := 0x24, ccDep1 := g.rdi / 128, ccDep2 := g.rdi / 64, rdi := g.rdi / 128, rip := 16 }
        have hrax' : gNext.rax + k < Vex.bitMod 32 := by show (g.rax + 1) + k < Vex.bitMod 32; omega
        obtain ⟨final, hrun, hrdi, hfinrax⟩ :=
          ih fuel gNext (by omega) hk_pos hdiv_lt hdiv_64 hrax'
        refine ⟨final, hrun, hrdi, ?_⟩
        simp only [groups, hsmall, ↓reduceIte]
        have hr1 : gNext.rax = g.rax + 1 := rfl
        have hr2 : gNext.rdi = g.rdi / 128 := rfl
        rw [hr1, hr2] at hfinrax
        omega

/-- Complete termination and functional correctness of the pinned LibVEX IRSB
lift of `sqlite3VarintLen` over ALL `UInt64` and arbitrary incoming scratch state. -/
theorem vexLength_finished (g : Vex.Guest) (bound : g.rdi < Vex.bitMod 64)
    (fuel : Nat) (enough : vexLengthBudget ≤ fuel) :
    ∃ final, Vex.execute .regOnly vexLengthBlocks {} fuel 0 g {} = .ok (final, {}) ∧
      final.rdi = 0 ∧ final.rax = groups 10 g.rdi := by
  unfold vexLengthBudget at enough
  obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, by omega⟩
  simp only [Vex.execute, find_block0, step_block0 g bound, Except.bind, bind]
  by_cases hsmall : g.rdi < 128
  · have hdiv0 : g.rdi / 128 = 0 := Nat.div_eq_of_lt hsmall
    simp only [hdiv0, beq_self_eq_true, ↓reduceIte]
    obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
    simp only [Vex.execute, find_block32, step_block32, groups, hsmall, ↓reduceIte,
      Except.bind, bind, pure, Except.pure]
    exact ⟨_, rfl, rfl, rfl⟩
  · have hdiv_pos : g.rdi / 128 ≠ 0 := by omega
    have hbeq : (g.rdi / 128 == 0) = false := beq_false_of_ne hdiv_pos
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
    have hd1_64 : g.rdi / 128 < Vex.bitMod 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound
    let g1 : Vex.Guest := { g with ccOp := 0x24, ccDep1 := g.rdi / 128, ccDep2 := g.rdi / 64, rdi := g.rdi / 128, rax := 1, rip := 11 }
    have hstep11 := step_block11 g1 hd1_64
    simp only [Vex.execute, find_block11]
    change ∃ final, (do
      match ← Vex.execBlock .regOnly {} lengthBlock11 g1 {} with
      | .done final s => pure (final, s)
      | .next addr g' s => Vex.execute .regOnly vexLengthBlocks {} f2 addr g' s) = .ok (final, {}) ∧
      final.rdi = 0 ∧ final.rax = groups 10 g.rdi
    rw [hstep11]
    simp only [g1, Except.bind, bind, show (1 % Vex.bitMod 32 + 1) % Vex.bitMod 32 = 2 by decide]
    by_cases hsmall2 : g.rdi / 128 < 128
    · have hdiv2 : g.rdi / 128 / 128 = 0 := Nat.div_eq_of_lt hsmall2
      simp only [hdiv2, beq_self_eq_true, ↓reduceIte]
      obtain ⟨f3, rfl⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
      simp only [Vex.execute, find_block25, step_block25, groups, hsmall, hsmall2, ↓reduceIte,
        Except.bind, bind, pure, Except.pure]
      exact ⟨_, rfl, rfl, rfl⟩
    · have hdiv2_pos : g.rdi / 128 / 128 ≠ 0 := by omega
      have hbeq2 : (g.rdi / 128 / 128 == 0) = false := beq_false_of_ne hdiv2_pos
      simp only [hbeq2, Bool.false_eq_true, ↓reduceIte]
      have hlt8 : g.rdi / 128 / 128 < 128 ^ 8 := by
        simp only [Vex.bitMod] at bound
        omega
      have h64_2 : g.rdi / 128 / 128 < Vex.bitMod 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hd1_64
      let gNext : Vex.Guest := { g with rax := 2, ccOp := 0x24, ccDep1 := g.rdi / 128 / 128, ccDep2 := g.rdi / 128 / 64, rdi := g.rdi / 128 / 128, rip := 16 }
      have hrax2 : gNext.rax + 8 < Vex.bitMod 32 := by show 2 + 8 < Vex.bitMod 32; decide
      obtain ⟨final, hrun, hrdi, hfinrax⟩ :=
        vex_loop 8 f2 gNext (by omega) (by decide) hlt8 h64_2 hrax2
      refine ⟨final, hrun, hrdi, ?_⟩
      have hg10 : groups 10 g.rdi = 1 + groups 9 (g.rdi / 128) := by simp [groups, hsmall]
      have hg9 : groups 9 (g.rdi / 128) = 1 + groups 8 (g.rdi / 128 / 128) := by simp [groups, hsmall2]
      have hr1 : gNext.rax = 2 := rfl
      have hr2 : gNext.rdi = g.rdi / 128 / 128 := rfl
      rw [hr1, hr2] at hfinrax
      omega

theorem vexLength_run_eq {σ : Type} (x : UInt64) (caller : σ)
    (fuel : Nat) (enough : vexLengthBudget ≤ fuel) :
    Vex.runLength vexLengthBlocks fuel x caller = .ok (measured x, caller) := by
  obtain ⟨final, hrun, _, hrax⟩ := vexLength_finished { rdi := x.toNat } x.toBitVec.isLt fuel enough
  unfold Vex.runLength
  rw [hrun]
  simp only [Except.bind, bind, pure, Except.pure, hrax, measured]
  have hlt : groups 10 x.toNat < Vex.bitMod 32 := by
    have hle : ∀ k y, groups k y ≤ k := by
      intro k
      induction k with
      | zero => intro _; exact Nat.le_refl 0
      | succ k ih =>
        intro y; simp only [groups]
        split
        · omega
        · have := ih (y / 128); omega
    have := hle 10 x.toNat
    unfold Vex.bitMod; omega
  rw [Nat.mod_eq_of_lt hlt]

/-! ## Operational fuel trace & terminal stability (separate from semantic refinement) -/

def vexStep (mode : Vex.Mode) (blocks : List Vex.Raw.Block) (l : Layout)
    (cfg : Nat × Vex.Guest × State) :
    Tick (Nat × Vex.Guest × State) (Except Vex.Fault (Vex.Guest × State)) :=
  match blocks.find? (·.address == cfg.1) with
  | none => .inr (.error (.badPC cfg.1))
  | some b =>
    match Vex.execBlock mode l b cfg.2.1 cfg.2.2 with
    | .ok (.next pc g' s') => .inl (pc, g', s')
    | .ok (.done g' s') => .inr (.ok (g', s'))
    | .error e => .inr (.error e)

theorem vex_scan (mode : Vex.Mode) (blocks : List Vex.Raw.Block) (l : Layout)
    (fuel pc : Nat) (g : Vex.Guest) (s : State) :
    (scan (vexStep mode blocks l) fuel (pc, g, s)).2.getD (.error .exhausted) =
      Vex.execute mode blocks l fuel pc g s := by
  induction fuel generalizing pc g s with
  | zero => rfl
  | succ fuel ih =>
    simp only [scan, vexStep, Vex.execute]
    cases hfind : blocks.find? (·.address == pc) with
    | none => rfl
    | some b =>
      simp only
      cases hstep : Vex.execBlock mode l b g s with
      | error e => rfl
      | ok flow =>
        cases flow with
        | done g' s' => rfl
        | next pc' g' s' => exact ih pc' g' s'

theorem vex_stable (mode : Vex.Mode) (blocks : List Vex.Raw.Block) (l : Layout)
    (pc : Nat) (g : Vex.Guest) (s : State) {n m : Nat} (le : n ≤ m)
    (done : Vex.execute mode blocks l n pc g s ≠ .error .exhausted) :
    Vex.execute mode blocks l m pc g s = Vex.execute mode blocks l n pc g s := by
  induction n generalizing m pc g s with
  | zero => exact absurd rfl done
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [Vex.execute] at done ⊢
      cases hfind : blocks.find? (·.address == pc) with
      | none => rfl
      | some b =>
        simp only [hfind] at done ⊢
        cases hstep : Vex.execBlock mode l b g s with
        | error e => rfl
        | ok flow =>
          simp only [hstep] at done ⊢
          cases flow with
          | done g' s' => rfl
          | next pc' g' s' =>
            exact ih pc' g' s' (Nat.le_of_succ_le_succ le) done

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
