module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateLength
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexBits
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexLength

/-! # Shared modular simulation lemmas for `GhidraToVex.Emit` combinators -/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Codec (Layout State)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.GhidraToVex

/-- Convert a boolean flag to `0`/`1`. -/
@[expose] def boolNat (b : Bool) : Nat := if b then 1 else 0

theorem boolNat_lt2 (b : Bool) : boolNat b < 2 := by cases b <;> decide
theorem boolNat_lt256 (b : Bool) : boolNat b < 256 := by cases b <;> decide

/-- Bounds on VEX lazy-flag registers so `GET:I64(cc_*)` always stays in 64-bit range. -/
@[expose] def CCBounds (g : Vex.Guest) : Prop :=
  g.ccOp < Vex.bitMod 64 ∧ g.ccDep1 < Vex.bitMod 64 ∧
  g.ccDep2 < Vex.bitMod 64 ∧ g.ccNdep < Vex.bitMod 64

/-- Core SSA/prefix invariant for `GhidraToVex.Emit` execution against the final `types` table. -/
structure EmitRun (mode : Vex.Mode) (l : Layout) (types : List Nat)
    (e : Emit) (g0 g : Vex.Guest) (env : Vex.TempEnv) (s0 s : State) : Prop where
  typesPrefix : e.types <+: types
  noExit : e.stmts.all (fun st => !isExitStmt st) = true
  execOk : Vex.execStmts mode l types e.stmts g0 [] s0 = .ok (.inl (g, env, s))
  envOk : ∀ id w v, (id, w, v) ∈ env →
    id < e.types.length ∧ Vex.validWidth w = true ∧ v < Vex.bitMod w ∧ types[id]? = some w

theorem EmitRun.congr {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e1 e2 : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    (hr : EmitRun mode l types e1 g0 g env s0 s)
    (ht : e1.types = e2.types) (hs : e1.stmts = e2.stmts) :
    EmitRun mode l types e2 g0 g env s0 s :=
  ⟨ht ▸ hr.typesPrefix, hs ▸ hr.noExit, hs ▸ hr.execOk, fun id w v hm =>
    let ⟨h1, h2, h3, h4⟩ := hr.envOk id w v hm; ⟨ht ▸ h1, h2, h3, h4⟩⟩

theorem lookupTemp_mem {env : Vex.TempEnv} {id w v : Nat}
    (h : Vex.lookupTemp env id = .ok (w, v)) : (id, w, v) ∈ env := by
  unfold Vex.lookupTemp at h
  cases hf : env.find? (·.1 == id) with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨k, pw, pv⟩
    simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    subst hpred
    exact hmem

theorem lookupTemp_cons_ne {env : Vex.TempEnv} {id k w v : Nat} (hne : k ≠ id) :
    Vex.lookupTemp ((k, w, v) :: env) id = Vex.lookupTemp env id := by
  simp [Vex.lookupTemp, List.find?, beq_false_of_ne hne]

theorem lookupTemp_cons_eq {env : Vex.TempEnv} {id w v : Nat} :
    Vex.lookupTemp ((id, w, v) :: env) id = .ok (w, v) := by
  simp [Vex.lookupTemp, List.find?]

theorem find?_none_of_lt {env : Vex.TempEnv} {bound : Nat}
    (h : ∀ id w v, (id, w, v) ∈ env → id < bound) :
    (env.find? (·.1 == bound)).isSome = false := by
  cases hf : env.find? (·.1 == bound) with
  | none => rfl
  | some p =>
    rcases p with ⟨id, w, v⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    have hlt := h id w v hmem
    omega

theorem getElem?_of_prefix_append {xs ys : List Nat} {w : Nat}
    (h : xs ++ [w] <+: ys) : ys[xs.length]? = some w := by
  rcases h with ⟨t, rfl⟩
  have heq : xs ++ [w] ++ t = xs ++ (w :: t) := by simp [List.append_assoc]
  rw [heq, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem prefix_of_prefix_append {α : Type} {xs ys zs : List α}
    (h : xs ++ ys <+: zs) : xs <+: zs := by
  rcases h with ⟨t, rfl⟩
  exact ⟨ys ++ t, by simp [List.append_assoc]⟩

theorem list_all_append {α : Type} {p : α → Bool} {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) : (xs ++ ys).all p = true := by
  simp [List.all_append, hx, hy]

/-- Preservation of `lookupTemp` across monotonic SSA extensions. -/
@[expose] def EnvExtends (e : Emit) (env env' : Vex.TempEnv) : Prop :=
  ∀ id w v, id < e.types.length → Vex.lookupTemp env id = .ok (w, v) →
    Vex.lookupTemp env' id = .ok (w, v)

theorem envExtends_refl (e : Emit) (env : Vex.TempEnv) : EnvExtends e env env :=
  fun _ _ _ _ h => h

theorem envExtends_cons {e : Emit} {env : Vex.TempEnv} {w v : Nat} :
    EnvExtends e env ((e.types.length, w, v) :: env) := by
  intro id w' v' hlt h
  rw [lookupTemp_cons_ne (by omega)]
  exact h

theorem envExtends_trans {e1 e2 : Emit} {env1 env2 env3 : Vex.TempEnv}
    (hle : e1.types.length ≤ e2.types.length)
    (h12 : EnvExtends e1 env1 env2) (h23 : EnvExtends e2 env2 env3) :
    EnvExtends e1 env1 env3 :=
  fun id w v hlt h => h23 id w v (Nat.lt_of_lt_of_le hlt hle) (h12 id w v hlt h)

theorem EnvExtends.preserve {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e : Emit} {g0 g : Vex.Guest} {env env' : Vex.TempEnv} {s0 s : State}
    (hr : EmitRun mode l types e g0 g env s0 s) (hext : EnvExtends e env env')
    {id w v : Nat} (hl : Vex.lookupTemp env id = .ok (w, v)) :
    Vex.lookupTemp env' id = .ok (w, v) :=
  hext id w v (hr.envOk id w v (lookupTemp_mem hl)).1 hl

/-! ## Fast `rfl` evaluation lemmas for `Vex.evalOp` (avoiding `simp [Vex.evalOp]`) -/

theorem evalOp_1Uto8 (a : Nat) : Vex.evalOp "Iop_1Uto8" [(1, a)] = .ok (8, a % 2) := rfl
theorem evalOp_8Uto32 (a : Nat) : Vex.evalOp "Iop_8Uto32" [(8, a)] = .ok (32, a % 256) := rfl
theorem evalOp_8Uto64 (a : Nat) : Vex.evalOp "Iop_8Uto64" [(8, a)] = .ok (64, a % 256) := rfl
theorem evalOp_32Uto64 (a : Nat) : Vex.evalOp "Iop_32Uto64" [(32, a)] = .ok (64, a % Vex.bitMod 32) := rfl
theorem evalOp_8Sto32 (a : Nat) :
    Vex.evalOp "Iop_8Sto32" [(8, a)] = .ok (32, if a < 128 then a else Vex.bitMod 32 - 256 + a) := rfl
theorem evalOp_32to8 (a : Nat) : Vex.evalOp "Iop_32to8" [(32, a)] = .ok (8, a % 256) := rfl
theorem evalOp_64to8 (a : Nat) : Vex.evalOp "Iop_64to8" [(64, a)] = .ok (8, a % 256) := rfl
theorem evalOp_64to32 (a : Nat) : Vex.evalOp "Iop_64to32" [(64, a)] = .ok (32, a % Vex.bitMod 32) := rfl
theorem evalOp_64to1 (a : Nat) : Vex.evalOp "Iop_64to1" [(64, a)] = .ok (1, a % 2) := rfl
theorem evalOp_add8 (a b : Nat) : Vex.evalOp "Iop_Add8" [(8, a), (8, b)] = .ok (8, (a + b) % 256) := rfl
theorem evalOp_add32 (a b : Nat) : Vex.evalOp "Iop_Add32" [(32, a), (32, b)] = .ok (32, (a + b) % Vex.bitMod 32) := rfl
theorem evalOp_add64 (a b : Nat) : Vex.evalOp "Iop_Add64" [(64, a), (64, b)] = .ok (64, (a + b) % Vex.bitMod 64) := rfl
theorem evalOp_sub8 (a b : Nat) : Vex.evalOp "Iop_Sub8" [(8, a), (8, b)] = .ok (8, (a + 256 - b) % 256) := rfl
theorem evalOp_sub32 (a b : Nat) : Vex.evalOp "Iop_Sub32" [(32, a), (32, b)] = .ok (32, (a + Vex.bitMod 32 - b) % Vex.bitMod 32) := rfl
theorem evalOp_sub64 (a b : Nat) : Vex.evalOp "Iop_Sub64" [(64, a), (64, b)] = .ok (64, (a + Vex.bitMod 64 - b) % Vex.bitMod 64) := rfl
theorem evalOp_mul64 (a b : Nat) : Vex.evalOp "Iop_Mul64" [(64, a), (64, b)] = .ok (64, (a * b) % Vex.bitMod 64) := rfl
theorem evalOp_and8 (a b : Nat) : Vex.evalOp "Iop_And8" [(8, a), (8, b)] = .ok (8, a &&& b) := rfl
theorem evalOp_and32 (a b : Nat) : Vex.evalOp "Iop_And32" [(32, a), (32, b)] = .ok (32, a &&& b) := rfl
theorem evalOp_and64 (a b : Nat) : Vex.evalOp "Iop_And64" [(64, a), (64, b)] = .ok (64, a &&& b) := rfl
theorem evalOp_or8 (a b : Nat) : Vex.evalOp "Iop_Or8" [(8, a), (8, b)] = .ok (8, a ||| b) := rfl
theorem evalOp_or32 (a b : Nat) : Vex.evalOp "Iop_Or32" [(32, a), (32, b)] = .ok (32, a ||| b) := rfl
theorem evalOp_or64 (a b : Nat) : Vex.evalOp "Iop_Or64" [(64, a), (64, b)] = .ok (64, a ||| b) := rfl
theorem evalOp_xor8 (a b : Nat) : Vex.evalOp "Iop_Xor8" [(8, a), (8, b)] = .ok (8, a ^^^ b) := rfl
theorem evalOp_xor32 (a b : Nat) : Vex.evalOp "Iop_Xor32" [(32, a), (32, b)] = .ok (32, a ^^^ b) := rfl
theorem evalOp_xor64 (a b : Nat) : Vex.evalOp "Iop_Xor64" [(64, a), (64, b)] = .ok (64, a ^^^ b) := rfl
theorem evalOp_shr8 (a b : Nat) (h : b < 8) : Vex.evalOp "Iop_Shr8" [(8, a), (8, b)] = .ok (8, a / 2 ^ b) := by
  change (if b < 8 then Except.ok (8, a / 2 ^ b) else Except.error (Vex.Fault.shiftOutOfRange 8 b)) = _; simp [h]
theorem evalOp_shr32 (a b : Nat) (h : b < 32) : Vex.evalOp "Iop_Shr32" [(32, a), (8, b)] = .ok (32, a / 2 ^ b) := by
  change (if b < 32 then Except.ok (32, a / 2 ^ b) else Except.error (Vex.Fault.shiftOutOfRange 32 b)) = _; simp [h]
theorem evalOp_shr64 (a b : Nat) (h : b < 64) : Vex.evalOp "Iop_Shr64" [(64, a), (8, b)] = .ok (64, a / 2 ^ b) := by
  change (if b < 64 then Except.ok (64, a / 2 ^ b) else Except.error (Vex.Fault.shiftOutOfRange 64 b)) = _; simp [h]
theorem evalOp_shl8 (a b : Nat) (h : b < 8) : Vex.evalOp "Iop_Shl8" [(8, a), (8, b)] = .ok (8, (a * 2 ^ b) % 256) := by
  change (if b < 8 then Except.ok (8, (a * 2 ^ b) % 256) else Except.error (Vex.Fault.shiftOutOfRange 8 b)) = _; simp [h]
theorem evalOp_shl32 (a b : Nat) (h : b < 32) : Vex.evalOp "Iop_Shl32" [(32, a), (8, b)] = .ok (32, (a * 2 ^ b) % Vex.bitMod 32) := by
  change (if b < 32 then Except.ok (32, (a * 2 ^ b) % Vex.bitMod 32) else Except.error (Vex.Fault.shiftOutOfRange 32 b)) = _; simp [h]
theorem evalOp_shl64 (a b : Nat) (h : b < 64) : Vex.evalOp "Iop_Shl64" [(64, a), (8, b)] = .ok (64, (a * 2 ^ b) % Vex.bitMod 64) := by
  change (if b < 64 then Except.ok (64, (a * 2 ^ b) % Vex.bitMod 64) else Except.error (Vex.Fault.shiftOutOfRange 64 b)) = _; simp [h]
theorem evalOp_cmpEQ8 (a b : Nat) : Vex.evalOp "Iop_CmpEQ8" [(8, a), (8, b)] = .ok (1, if a == b then 1 else 0) := rfl
theorem evalOp_cmpEQ32 (a b : Nat) : Vex.evalOp "Iop_CmpEQ32" [(32, a), (32, b)] = .ok (1, if a == b then 1 else 0) := rfl
theorem evalOp_cmpEQ64 (a b : Nat) : Vex.evalOp "Iop_CmpEQ64" [(64, a), (64, b)] = .ok (1, if a == b then 1 else 0) := rfl
theorem evalOp_cmpNE8 (a b : Nat) : Vex.evalOp "Iop_CmpNE8" [(8, a), (8, b)] = .ok (1, if a != b then 1 else 0) := by
  change Except.ok (1, if a == b then 0 else 1) = _; cases h : (a == b) <;> simp [bne, h]
theorem evalOp_cmpNE32 (a b : Nat) : Vex.evalOp "Iop_CmpNE32" [(32, a), (32, b)] = .ok (1, if a != b then 1 else 0) := by
  change Except.ok (1, if a == b then 0 else 1) = _; cases h : (a == b) <;> simp [bne, h]
theorem evalOp_cmpNE64 (a b : Nat) : Vex.evalOp "Iop_CmpNE64" [(64, a), (64, b)] = .ok (1, if a != b then 1 else 0) := by
  change Except.ok (1, if a == b then 0 else 1) = _; cases h : (a == b) <;> simp [bne, h]

theorem opForWidth_ok {p : String} {w : Nat} {name : String} (h : opForWidth p w = .ok name) :
    (w = 8 ∧ name = p ++ "8") ∨ (w = 32 ∧ name = p ++ "32") ∨ (w = 64 ∧ name = p ++ "64") := by
  unfold opForWidth at h
  split at h
  · cases h; exact Or.inl ⟨rfl, rfl⟩
  · cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · cases h; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · cases h
theorem evalOp_cmpLT32U (a b : Nat) : Vex.evalOp "Iop_CmpLT32U" [(32, a), (32, b)] = .ok (1, if a < b then 1 else 0) := rfl
theorem evalOp_cmpLT64U (a b : Nat) : Vex.evalOp "Iop_CmpLT64U" [(64, a), (64, b)] = .ok (1, if a < b then 1 else 0) := rfl
theorem evalOp_cmpLT32S (a b : Nat) :
    Vex.evalOp "Iop_CmpLT32S" [(32, a), (32, b)] =
      .ok (1, if (BitVec.ofNat 32 a).toInt < (BitVec.ofNat 32 b).toInt then 1 else 0) := rfl
theorem evalOp_cmpLT64S (a b : Nat) :
    Vex.evalOp "Iop_CmpLT64S" [(64, a), (64, b)] =
      .ok (1, if (BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt then 1 else 0) := rfl

/-! ## Core `Emit` step lemmas -/

theorem freshTmp_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s s' : State}
    {w v : Nat} {expr : Vex.Raw.Expr}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hpref : (e.freshTmp w expr).2.types <+: types)
    (hw : Vex.validWidth w = true)
    (hv : v < Vex.bitMod w)
    (heval : Vex.evalExpr mode l g env s expr = .ok (w, v, s')) :
    EmitRun mode l types (e.freshTmp w expr).2 g0 g ((e.types.length, w, v) :: env) s0 s' := by
  have hget : types[e.types.length]? = some w := getElem?_of_prefix_append hpref
  have hfr : (env.find? (·.1 == e.types.length)).isSome = false :=
    find?_none_of_lt (fun id w' v' hm => (hr.envOk id w' v' hm).1)
  have hexec : Vex.execStmts mode l types (e.stmts ++ [.wrTmp e.types.length expr]) g0 [] s0 =
      .ok (.inl (g, (e.types.length, w, v) :: env, s')) := by
    rw [execStmts_append hr.noExit hr.execOk]
    rw [execStmts_wrTmp hget hw hfr heval]
    rfl
  refine ⟨hpref, list_all_append hr.noExit (by rfl), hexec, ?_⟩
  intro id' w' v' hmem
  rcases List.mem_cons.mp hmem with heq | htail
  · cases heq
    exact ⟨by simp [Emit.freshTmp], hw, hv, hget⟩
  · obtain ⟨hlt, hw', hv', hget'⟩ := hr.envOk id' w' v' htail
    exact ⟨by simp [Emit.freshTmp]; omega, hw', hv', hget'⟩

theorem freshTmp_step {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s s' : State}
    {w v : Nat} {expr : Vex.Raw.Expr}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hpref : (e.freshTmp w expr).2.types <+: types)
    (hw : Vex.validWidth w = true)
    (hv : v < Vex.bitMod w)
    (heval : Vex.evalExpr mode l g env s expr = .ok (w, v, s')) :
    ∃ env', EmitRun mode l types (e.freshTmp w expr).2 g0 g env' s0 s' ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' (e.freshTmp w expr).1 = .ok (w, v) :=
  ⟨_, freshTmp_sim hr hpref hw hv heval, envExtends_cons, lookupTemp_cons_eq⟩

theorem putStmt_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e : Emit} {g0 g g' : Vex.Guest} {env : Vex.TempEnv} {s0 s s' : State}
    {offset v : Nat} {expr : Vex.Raw.Expr}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hnotRip : offset ≠ Vex.offRIP)
    (heval : Vex.evalExpr mode l g env s expr = .ok (64, v, s'))
    (hwr : g.write offset 64 v = .ok g') :
    EmitRun mode l types (e.putStmt offset expr) g0 g' env s0 s' := by
  have hexec : Vex.execStmts mode l types (e.stmts ++ [.put offset expr]) g0 [] s0 =
      .ok (.inl (g', env, s')) := by
    rw [execStmts_append hr.noExit hr.execOk]
    rw [execStmts_put hnotRip heval hwr]
    rfl
  exact ⟨hr.typesPrefix, list_all_append hr.noExit (by rfl), hexec, hr.envOk⟩

theorem evalExpr_tmp {mode : Vex.Mode} {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv} {s : State}
    {tid w v : Nat} (h : Vex.lookupTemp env tid = .ok (w, v)) :
    Vex.evalExpr mode l g env s (.tmp tid) = .ok (w, v, s) := by
  simp [Vex.evalExpr, h, Except.bind, bind, pure, Except.pure]

theorem evalExpr_const {mode : Vex.Mode} {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv} {s : State}
    {w v : Nat} (hw : Vex.validWidth w = true) (hv : v < Vex.bitMod w) :
    Vex.evalExpr mode l g env s (.const w v) = .ok (w, v, s) := by
  simp [Vex.evalExpr, hw, hv]

theorem evalExpr_get {mode : Vex.Mode} {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv} {s : State}
    {off w v : Nat} (h : g.read off w = .ok v) :
    Vex.evalExpr mode l g env s (.get off w) = .ok (w, v, s) := by
  simp [Vex.evalExpr, h, Except.bind, bind, pure, Except.pure]

theorem evalExpr_op1 {mode : Vex.Mode} {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv} {s s1 : State}
    {name : String} {a : Vex.Raw.Expr} {wa va wr vr : Nat}
    (ha : Vex.evalExpr mode l g env s a = .ok (wa, va, s1))
    (hop : Vex.evalOp name [(wa, va)] = .ok (wr, vr)) :
    Vex.evalExpr mode l g env s (.op name [a]) = .ok (wr, vr, s1) := by
  simp [Vex.evalExpr, Vex.evalExprList, ha, hop, Except.bind, bind, pure, Except.pure]

theorem evalExpr_op2 {mode : Vex.Mode} {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv}
    {s s1 s2 : State} {name : String} {a b : Vex.Raw.Expr} {wa va wb vb wr vr : Nat}
    (ha : Vex.evalExpr mode l g env s a = .ok (wa, va, s1))
    (hb : Vex.evalExpr mode l g env s1 b = .ok (wb, vb, s2))
    (hop : Vex.evalOp name [(wa, va), (wb, vb)] = .ok (wr, vr)) :
    Vex.evalExpr mode l g env s (.op name [a, b]) = .ok (wr, vr, s2) := by
  simp [Vex.evalExpr, Vex.evalExprList, ha, hb, hop, Except.bind, bind, pure, Except.pure]

theorem evalExpr_ite {mode : Vex.Mode} {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv}
    {s s1 s2 s3 : State} {ce te fe : Vex.Raw.Expr} {cv w tv fv : Nat}
    (hc : Vex.evalExpr mode l g env s ce = .ok (1, cv, s1))
    (ht : Vex.evalExpr mode l g env s1 te = .ok (w, tv, s2))
    (hf : Vex.evalExpr mode l g env s2 fe = .ok (w, fv, s3)) :
    Vex.evalExpr mode l g env s (.ite ce te fe) = .ok (w, if cv == 1 then tv else fv, s3) := by
  simp [Vex.evalExpr, hc, ht, hf, Except.bind, bind, pure, Except.pure]

theorem evalExpr_ccall5 {mode : Vex.Mode} {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv}
    {s : State} {callee : String} {retW : Nat} {e0 e1 e2 e3 e4 : Vex.Raw.Expr}
    {w0 v0 w1 v1 w2 v2 w3 v3 w4 v4 wr vr : Nat}
    (h0 : Vex.evalExpr mode l g env s e0 = .ok (w0, v0, s))
    (h1 : Vex.evalExpr mode l g env s e1 = .ok (w1, v1, s))
    (h2 : Vex.evalExpr mode l g env s e2 = .ok (w2, v2, s))
    (h3 : Vex.evalExpr mode l g env s e3 = .ok (w3, v3, s))
    (h4 : Vex.evalExpr mode l g env s e4 = .ok (w4, v4, s))
    (hcc : Vex.evalCCall callee retW [(w0, v0), (w1, v1), (w2, v2), (w3, v3), (w4, v4)] = .ok (wr, vr)) :
    Vex.evalExpr mode l g env s (.ccall callee retW [e0, e1, e2, e3, e4]) = .ok (wr, vr, s) := by
  simp [Vex.evalExpr, Vex.evalExprList, h0, h1, h2, h3, h4, hcc, Except.bind, bind, pure, Except.pure]

/-! ## Marks & RET block lemmas -/

theorem emitMarkSpans_noExit (ms : List MarkSpan) :
    (emitMarkSpans ms).all (fun st => !isExitStmt st) = true := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [emitMarkSpans, List.map_cons, List.all_cons, isExitStmt, Bool.not_false, Bool.true_and]
    exact ih

theorem emitMarkSpans_exec {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {startAddr total : Nat} {ms : List MarkSpan} {g : Vex.Guest} {env : Vex.TempEnv} {s : State}
    (hchk : checkMarkSpans startAddr ms = .ok total) :
    Vex.execStmts mode l types (emitMarkSpans ms) g env s = .ok (.inl (g, env, s)) := by
  unfold checkMarkSpans at hchk
  cases ms with
  | nil => simp [throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hchk
  | cons m rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hchk
    have hgo : ∀ (xs : List MarkSpan) (exp tot : Nat),
        checkMarkSpans.go exp tot xs = .ok total →
        Vex.execStmts mode l types (emitMarkSpans xs) g env s = .ok (.inl (g, env, s)) := by
      intro xs
      induction xs with
      | nil => intro _ _ _; rfl
      | cons hd tl ih =>
        intro exp tot h
        unfold checkMarkSpans.go at h
        by_cases hbad : (hd.len == 0 || hd.len > 15) = true
        · simp [hbad, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
        simp only [hbad, Bool.false_eq_true, ↓reduceIte, Except.bind, bind] at h
        by_cases hne : (hd.pc != exp) = true
        · simp [hne, throw, throwThe, MonadExceptOf.throw] at h
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hov : hd.pc + hd.len ≥ Vex.bitMod 64
        · simp [hov, throw, throwThe, MonadExceptOf.throw] at h
        simp only [hov, ↓reduceIte] at h
        have hlenPos : 0 < hd.len := by
          have h0 : ¬(hd.len == 0) = true := fun h0 => hbad (by simp [h0])
          have h0' : hd.len ≠ 0 := by simpa using h0
          omega
        have hlenLe : hd.len ≤ 15 := by
          have h1 : ¬(decide (hd.len > 15) = true) := fun h1 => hbad (by simp [h1])
          have h1' : ¬(hd.len > 15) := by simpa using h1
          omega
        simp only [emitMarkSpans, List.map_cons]
        rw [execStmts_mark ⟨hlenPos, hlenLe⟩ (by omega)]
        exact ih _ _ h
    exact hgo (m :: rest) startAddr 0 hchk

theorem emitRetBlock_exec {mode : Vex.Mode} {l : Layout} {pc size : Nat}
    {g : Vex.Guest} {s : State} (hsize : 0 < size ∧ size ≤ 15) :
    Vex.execBlock mode l (emitRetBlock pc size) g s = .ok (.done g s) := by
  have hlen1 : 0 < size := hsize.1
  have hlen2 : size ≤ 15 := hsize.2
  simp [Vex.execBlock, emitRetBlock, Vex.splitRetSuffix, Vex.matchRetSuffix,
    Vex.execStmts, Vex.checkRetTemps, Vex.checkRetTemp, Vex.offRIP, Vex.offRSP, hlen1, hlen2,
    Except.bind, bind, pure, Except.pure]

theorem appendRetSuffix_split (e : Emit) (retPc retLen : Nat)
    (hsize : 0 < retLen ∧ retLen ≤ 15) :
    (e.appendRetSuffix retPc retLen).1 = e.types.length + 1 ∧
    (e.appendRetSuffix retPc retLen).2.types = e.types ++ [64, 64, 64, 64] ∧
    Vex.splitRetSuffix (e.appendRetSuffix retPc retLen).2.stmts =
      (e.stmts, some ⟨retPc, retLen, e.types.length, e.types.length + 1,
                      e.types.length + 2, e.types.length + 3⟩) := by
  dsimp only [Emit.appendRetSuffix, Emit.addStmt, Emit.freshTmp, Emit.putStmt]
  have h1 : 0 < retLen := hsize.1
  have h2 : retLen ≤ 15 := hsize.2
  let retStmts : List Vex.Raw.Stmt := [
    .mark retPc retLen 0,
    .wrTmp e.types.length (.get Vex.offRSP 64),
    .wrTmp (e.types.length + 1) (.load .le 64 (.tmp e.types.length)),
    .wrTmp (e.types.length + 2) (.op "Iop_Add64" [.tmp e.types.length, .const 64 8]),
    .put Vex.offRSP (.tmp (e.types.length + 2)),
    .wrTmp (e.types.length + 3) (.op "Iop_Sub64" [.tmp (e.types.length + 2), .const 64 128]),
    .abiHint (.tmp (e.types.length + 3)) 128 (.tmp (e.types.length + 1))
  ]
  have hlen : (e.stmts ++ retStmts).length = e.stmts.length + 7 := by simp [retStmts]
  have hne01 : (e.types.length != e.types.length + 1) = true := by simp [bne]
  have hne02 : (e.types.length != e.types.length + 2) = true := by simp [bne]
  have hne03 : (e.types.length != e.types.length + 3) = true := by simp [bne]
  have hne12 : (e.types.length + 1 != e.types.length + 2) = true := by simp [bne]
  have hne13 : (e.types.length + 1 != e.types.length + 3) = true := by simp [bne]
  have hne23 : (e.types.length + 2 != e.types.length + 3) = true := by simp [bne]
  refine ⟨by simp, by simp [List.append_assoc], ?_⟩
  unfold Vex.splitRetSuffix
  have hstmts : (((((((e.stmts ++ [.mark retPc retLen 0]) ++
      [.wrTmp e.types.length (.get Vex.offRSP 64)]) ++
      [.wrTmp (e.types ++ [64]).length (.load .le 64 (.tmp e.types.length))]) ++
      [.wrTmp ((e.types ++ [64]) ++ [64]).length (.op "Iop_Add64" [.tmp e.types.length, .const 64 8])]) ++
      [.put Vex.offRSP (.tmp ((e.types ++ [64]) ++ [64]).length)]) ++
      [.wrTmp (((e.types ++ [64]) ++ [64]) ++ [64]).length
        (.op "Iop_Sub64" [.tmp ((e.types ++ [64]) ++ [64]).length, .const 64 128])]) ++
      [.abiHint (.tmp (((e.types ++ [64]) ++ [64]) ++ [64]).length) 128 (.tmp (e.types ++ [64]).length)]) =
      e.stmts ++ retStmts := by
    simp [retStmts, List.append_assoc]
  rw [hstmts, hlen]
  have hge7 : ¬(e.stmts.length + 7 < 7) := by omega
  simp only [hge7, ↓reduceIte, Nat.add_sub_cancel, List.take_left, List.drop_left]
  simp [retStmts, Vex.matchRetSuffix, Vex.offRSP, h1, h2, hne01, hne02, hne03, hne12, hne13, hne23]

/-! ## Flag combinator lemmas (`readArchFlag`, `ensureFlagsLoaded`, `flushFlags`) -/

theorem readArchFlag_types (e : Emit) (cond : Nat) :
    (e.readArchFlag cond).2.types = e.types ++ [64, 64, 64, 64, 64, 8] := by
  simp [Emit.readArchFlag, Emit.freshTmp, List.append_assoc]

theorem readArchFlag_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {f : Vex.Flags} {cond : Nat} {b : Bool}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hpref : (e.readArchFlag cond).2.types <+: types)
    (hcc : CCBounds g)
    (hcond : cond < Vex.bitMod 64)
    (hfl : Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 = .ok f)
    (hcd : Vex.evalCondCode cond f = .ok b) :
    ∃ env', EmitRun mode l types (e.readArchFlag cond).2 g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' (e.readArchFlag cond).1 = .ok (8, boolNat b) := by
  obtain ⟨hccOp, hd1, hd2, hnd⟩ := hcc
  unfold Emit.readArchFlag at hpref ⊢
  dsimp only at hpref ⊢
  have hp5 : (e.freshTmp 64 (.get Vex.offCCOp 64)).2.types ++ [64] ++ [64] ++ [64] ++ [64] <+: types := by
    simpa [Emit.freshTmp, List.append_assoc] using prefix_of_prefix_append hpref
  have hp4 := prefix_of_prefix_append hp5
  have hp3 := prefix_of_prefix_append hp4
  have hp2 := prefix_of_prefix_append hp3
  have hp1 := prefix_of_prefix_append hp2
  obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl hccOp (evalExpr_get (off := Vex.offCCOp) rfl)
  obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl hd1 (evalExpr_get (off := Vex.offCCDep1) rfl)
  obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp3 rfl hd2 (evalExpr_get (off := Vex.offCCDep2) rfl)
  obtain ⟨ev4, hr4, he4, h4⟩ := freshTmp_step hr3 hp4 rfl hnd (evalExpr_get (off := Vex.offCCNdep) rfl)
  have h1_4 := he4.preserve hr3 (he3.preserve hr2 (he2.preserve hr1 h1))
  have h2_4 := he4.preserve hr3 (he3.preserve hr2 h2)
  have h3_4 := he4.preserve hr3 h3
  have hccall : Vex.evalExpr mode l g ev4 s
      (.ccall "amd64g_calculate_condition" 64
        [.const 64 cond, .tmp (e.freshTmp 64 (.get Vex.offCCOp 64)).1,
         .tmp ((e.freshTmp 64 (.get Vex.offCCOp 64)).2.freshTmp 64 (.get Vex.offCCDep1 64)).1,
         .tmp (((e.freshTmp 64 (.get Vex.offCCOp 64)).2.freshTmp 64 (.get Vex.offCCDep1 64)).2.freshTmp 64 (.get Vex.offCCDep2 64)).1,
         .tmp ((((e.freshTmp 64 (.get Vex.offCCOp 64)).2.freshTmp 64 (.get Vex.offCCDep1 64)).2.freshTmp 64 (.get Vex.offCCDep2 64)).2.freshTmp 64 (.get Vex.offCCNdep 64)).1]) =
      .ok (64, boolNat b, s) :=
    evalExpr_ccall5 (evalExpr_const rfl hcond) (evalExpr_tmp h1_4) (evalExpr_tmp h2_4)
      (evalExpr_tmp h3_4) (evalExpr_tmp h4)
      (by simp only [Vex.evalCCall, hfl, hcd, Except.bind, bind, pure, Except.pure, boolNat])
  have hbn64 : boolNat b < Vex.bitMod 64 := Nat.lt_of_lt_of_le (boolNat_lt2 b) (by decide)
  obtain ⟨ev5, hr5, he5, h5⟩ := freshTmp_step hr4 hp5 rfl hbn64 hccall
  have hmod256 : boolNat b % 256 = boolNat b := Nat.mod_eq_of_lt (boolNat_lt256 b)
  obtain ⟨ev6, hr6, he6, h6⟩ := freshTmp_step hr5 hpref rfl (boolNat_lt256 b)
    (evalExpr_op1 (evalExpr_tmp h5) (by rw [evalOp_64to8, hmod256]))
  exact ⟨ev6, hr6,
    envExtends_trans (by simp [Emit.freshTmp]) he1
      (envExtends_trans (by simp [Emit.freshTmp]) he2
        (envExtends_trans (by simp [Emit.freshTmp]) he3
          (envExtends_trans (by simp [Emit.freshTmp]) he4
            (envExtends_trans (by simp [Emit.freshTmp]) he5 he6)))), h6⟩

theorem ensureFlagsLoaded_prefix (e : Emit) : e.types <+: e.ensureFlagsLoaded.types := by
  unfold Emit.ensureFlagsLoaded
  cases e.flagsDirty
  · simp [Emit.readArchFlag, Emit.freshTmp, List.append_assoc]
  · exact List.prefix_refl _

theorem ensureFlagsLoaded_tempMap (e : Emit) : e.ensureFlagsLoaded.tempMap = e.tempMap := by
  unfold Emit.ensureFlagsLoaded
  cases e.flagsDirty <;> simp [Emit.readArchFlag, Emit.freshTmp]

theorem ensureFlagsLoaded_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State} {fl : Vex.Flags}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hpref : e.ensureFlagsLoaded.types <+: types)
    (hcc : CCBounds g)
    (hfl : e.flagsDirty = false → Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 = .ok fl)
    (hdirty : e.flagsDirty = true →
      Vex.lookupTemp env e.curCF = .ok (8, boolNat fl.cf) ∧
      Vex.lookupTemp env e.curPF = .ok (8, boolNat fl.pf) ∧
      Vex.lookupTemp env e.curZF = .ok (8, boolNat fl.zf) ∧
      Vex.lookupTemp env e.curSF = .ok (8, boolNat fl.sf) ∧
      Vex.lookupTemp env e.curOF = .ok (8, boolNat fl.of_)) :
    ∃ env', EmitRun mode l types e.ensureFlagsLoaded g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      e.ensureFlagsLoaded.flagsDirty = true ∧
      Vex.lookupTemp env' e.ensureFlagsLoaded.curCF = .ok (8, boolNat fl.cf) ∧
      Vex.lookupTemp env' e.ensureFlagsLoaded.curPF = .ok (8, boolNat fl.pf) ∧
      Vex.lookupTemp env' e.ensureFlagsLoaded.curZF = .ok (8, boolNat fl.zf) ∧
      Vex.lookupTemp env' e.ensureFlagsLoaded.curSF = .ok (8, boolNat fl.sf) ∧
      Vex.lookupTemp env' e.ensureFlagsLoaded.curOF = .ok (8, boolNat fl.of_) := by
  cases hd : e.flagsDirty with
  | true =>
    have heq : e.ensureFlagsLoaded = e := by simp [Emit.ensureFlagsLoaded, hd]
    rw [heq]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hdirty hd
    exact ⟨env, hr, envExtends_refl e env, hd, h1, h2, h3, h4, h5⟩
  | false =>
    unfold Emit.ensureFlagsLoaded at hpref ⊢
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at hpref ⊢
    have hfl' := hfl hd
    let r1 := e.readArchFlag Vex.condB
    let r2 := r1.2.readArchFlag Vex.condP
    let r3 := r2.2.readArchFlag Vex.condZ
    let r4 := r3.2.readArchFlag Vex.condS
    let r5 := r4.2.readArchFlag Vex.condO
    have hp5 : r5.2.types <+: types := hpref
    have hp4 : r4.2.types <+: types := by
      have : r4.2.types ++ [64, 64, 64, 64, 64, 8] = r5.2.types := (readArchFlag_types _ _).symm
      rw [← this] at hp5; exact prefix_of_prefix_append hp5
    have hp3 : r3.2.types <+: types := by
      have : r3.2.types ++ [64, 64, 64, 64, 64, 8] = r4.2.types := (readArchFlag_types _ _).symm
      rw [← this] at hp4; exact prefix_of_prefix_append hp4
    have hp2 : r2.2.types <+: types := by
      have : r2.2.types ++ [64, 64, 64, 64, 64, 8] = r3.2.types := (readArchFlag_types _ _).symm
      rw [← this] at hp3; exact prefix_of_prefix_append hp3
    have hp1 : r1.2.types <+: types := by
      have : r1.2.types ++ [64, 64, 64, 64, 64, 8] = r2.2.types := (readArchFlag_types _ _).symm
      rw [← this] at hp2; exact prefix_of_prefix_append hp2
    obtain ⟨env1, hr1, he1, hcf⟩ := readArchFlag_sim hr hp1 hcc (by decide) hfl' (by rfl)
    obtain ⟨env2, hr2, he2, hpf⟩ := readArchFlag_sim hr1 hp2 hcc (by decide) hfl' (by rfl)
    obtain ⟨env3, hr3, he3, hzf⟩ := readArchFlag_sim hr2 hp3 hcc (by decide) hfl' (by rfl)
    obtain ⟨env4, hr4, he4, hsf⟩ := readArchFlag_sim hr3 hp4 hcc (by decide) hfl' (by rfl)
    obtain ⟨env5, hr5, he5, hof⟩ := readArchFlag_sim hr4 hp5 hcc (by decide) hfl' (by rfl)
    have hle1 : e.types.length ≤ r1.2.types.length := by simp [r1, readArchFlag_types]
    have hle2 : r1.2.types.length ≤ r2.2.types.length := by simp [r2, readArchFlag_types]
    have hle3 : r2.2.types.length ≤ r3.2.types.length := by simp [r3, readArchFlag_types]
    have hle4 : r3.2.types.length ≤ r4.2.types.length := by simp [r4, readArchFlag_types]
    have he15 := envExtends_trans hle2 he2 (envExtends_trans hle3 he3 (envExtends_trans hle4 he4 he5))
    have he25 := envExtends_trans hle3 he3 (envExtends_trans hle4 he4 he5)
    have he35 := envExtends_trans hle4 he4 he5
    exact ⟨env5, hr5.congr rfl rfl, envExtends_trans hle1 he1 he15, trivial,
      he15.preserve hr1 hcf, he25.preserve hr2 hpf, he35.preserve hr3 hzf, he5.preserve hr4 hsf, hof⟩

theorem flushFlags_prefix (e : Emit) : e.types <+: e.flushFlags.types := by
  unfold Emit.flushFlags
  cases e.flagsDirty
  · exact List.prefix_refl _
  · simp [Emit.packFlagBit, Emit.freshTmp, Emit.putStmt, List.append_assoc]

theorem packFlagBit_types (em : Emit) (ft sh : Nat) :
    (em.packFlagBit ft sh).2.types = em.types ++ (if sh == 0 then [64, 64] else [64, 64, 64]) := by
  unfold Emit.packFlagBit
  cases (sh == 0) <;> simp [Emit.freshTmp, List.append_assoc]

theorem packFlagBit_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {em : Emit} {g0 g : Vex.Guest} {ev : Vex.TempEnv} {s0 s : State}
    {ft sh : Nat} {b : Bool}
    (hrem : EmitRun mode l types em g0 g ev s0 s)
    (hft : Vex.lookupTemp ev ft = .ok (8, boolNat b))
    (hsh : sh < 64)
    (hpr : (em.packFlagBit ft sh).2.types <+: types) :
    ∃ ev', EmitRun mode l types (em.packFlagBit ft sh).2 g0 g ev' s0 s ∧
      EnvExtends em ev ev' ∧
      Vex.lookupTemp ev' (em.packFlagBit ft sh).1 = .ok (64, if b then 2 ^ sh else 0) := by
  unfold Emit.packFlagBit at hpr ⊢
  have hb256 : boolNat b % 256 = boolNat b := Nat.mod_eq_of_lt (boolNat_lt256 b)
  have hb64 : boolNat b < Vex.bitMod 64 := Nat.lt_of_lt_of_le (boolNat_lt2 b) (by decide)
  have hband : boolNat b &&& 1 = boolNat b := by cases b <;> rfl
  by_cases hsh0 : sh = 0
  · subst hsh0
    simp only [beq_self_eq_true, ↓reduceIte] at hpr ⊢
    have hp1 : (em.freshTmp 64 (.op "Iop_8Uto64" [.tmp ft])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpr)
    obtain ⟨ev1, hr1, he1, hw64⟩ := freshTmp_step hrem hp1 rfl hb64
      (evalExpr_op1 (evalExpr_tmp hft) (by rw [evalOp_8Uto64, hb256]))
    obtain ⟨ev2, hr2, he2, hb1⟩ := freshTmp_step hr1 hpr rfl hb64
      (evalExpr_op2 (evalExpr_tmp hw64) (evalExpr_const rfl (by decide)) (by rw [evalOp_and64, hband]))
    have hval : boolNat b = if b then 2 ^ 0 else 0 := by cases b <;> rfl
    rw [hval] at hb1
    exact ⟨ev2, hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2, hb1⟩
  · have hsh0b : (sh == 0) = false := beq_false_of_ne hsh0
    simp only [hsh0b, Bool.false_eq_true, ↓reduceIte] at hpr ⊢
    have hp2 :
        ((em.freshTmp 64 (.op "Iop_8Uto64" [.tmp ft])).2.freshTmp 64
          (.op "Iop_And64" [.tmp (em.freshTmp 64 (.op "Iop_8Uto64" [.tmp ft])).1, .const 64 1])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpr)
    have hp1 : (em.freshTmp 64 (.op "Iop_8Uto64" [.tmp ft])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hp2)
    obtain ⟨ev1, hr1, he1, hw64⟩ := freshTmp_step hrem hp1 rfl hb64
      (evalExpr_op1 (evalExpr_tmp hft) (by rw [evalOp_8Uto64, hb256]))
    obtain ⟨ev2, hr2, he2, hb1⟩ := freshTmp_step hr1 hp2 rfl hb64
      (evalExpr_op2 (evalExpr_tmp hw64) (evalExpr_const rfl (by decide)) (by rw [evalOp_and64, hband]))
    have hres_lt : (if b then 2 ^ sh else 0) < Vex.bitMod 64 := by
      cases b
      · simp [Vex.bitMod]
      · exact Nat.pow_lt_pow_right (by decide) hsh
    have hsh_lt8 : sh < Vex.bitMod 8 := by unfold Vex.bitMod; omega
    have hop_shl : Vex.evalOp "Iop_Shl64" [(64, boolNat b), (8, sh)] = .ok (64, if b then 2 ^ sh else 0) := by
      rw [evalOp_shl64 _ _ hsh]
      cases b
      · simp [boolNat]
      · simp only [boolNat, ↓reduceIte, Nat.one_mul, Vex.bitMod]
        rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hsh)]
    obtain ⟨ev3, hr3, he3, hres⟩ := freshTmp_step hr2 hpr rfl hres_lt
      (evalExpr_op2 (evalExpr_tmp hb1) (evalExpr_const rfl hsh_lt8) hop_shl)
    exact ⟨ev3, hr3, envExtends_trans (by simp [Emit.freshTmp]) he1
      (envExtends_trans (by simp [Emit.freshTmp]) he2 he3), hres⟩

private theorem packFlags_or_eq (fl : Vex.Flags) :
    ((((if fl.cf then 2 ^ 0 else 0) ||| (if fl.pf then 2 ^ 2 else 0)) |||
      (if fl.zf then 2 ^ 6 else 0)) ||| (if fl.sf then 2 ^ 7 else 0)) |||
      (if fl.of_ then 2 ^ 11 else 0) = fl.pack := by
  cases fl with
  | mk cf pf zf sf of_ =>
    cases cf <;> cases pf <;> cases zf <;> cases sf <;> cases of_ <;> rfl

theorem flushFlags_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State} {fl : Vex.Flags}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hpref : e.flushFlags.types <+: types)
    (hcc : CCBounds g)
    (hfl : e.flagsDirty = false → Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 = .ok fl)
    (hdirty : e.flagsDirty = true →
      Vex.lookupTemp env e.curCF = .ok (8, boolNat fl.cf) ∧
      Vex.lookupTemp env e.curPF = .ok (8, boolNat fl.pf) ∧
      Vex.lookupTemp env e.curZF = .ok (8, boolNat fl.zf) ∧
      Vex.lookupTemp env e.curSF = .ok (8, boolNat fl.sf) ∧
      Vex.lookupTemp env e.curOF = .ok (8, boolNat fl.of_)) :
    ∃ g' env', EmitRun mode l types e.flushFlags g0 g' env' s0 s ∧
      EnvExtends e env env' ∧
      g'.rax = g.rax ∧ g'.rcx = g.rcx ∧ g'.rdx = g.rdx ∧ g'.rsp = g.rsp ∧
      g'.rsi = g.rsi ∧ g'.rdi = g.rdi ∧ g'.r8 = g.r8 ∧ g'.r9 = g.r9 ∧
      CCBounds g' ∧
      Vex.evalFlags g'.ccOp g'.ccDep1 g'.ccDep2 = .ok fl ∧
      e.flushFlags.flagsDirty = false := by
  cases hd : e.flagsDirty with
  | false =>
    have heq : e.flushFlags = e := by simp [Emit.flushFlags, hd]
    rw [heq]
    exact ⟨g, env, hr, envExtends_refl e env, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcc, hfl hd, hd⟩
  | true =>
    unfold Emit.flushFlags at hpref ⊢
    simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpref ⊢
    obtain ⟨hcf, hpf, hzf, hsf, hof⟩ := hdirty hd
    have hcur_pack : ∀ (em : Emit) (ft sh : Nat),
        (em.packFlagBit ft sh).2.curPF = em.curPF ∧
        (em.packFlagBit ft sh).2.curZF = em.curZF ∧
        (em.packFlagBit ft sh).2.curSF = em.curSF ∧
        (em.packFlagBit ft sh).2.curOF = em.curOF := by
      intro em ft sh; unfold Emit.packFlagBit; cases (sh == 0) <;> exact ⟨rfl, rfl, rfl, rfl⟩
    cases hCF : e.packFlagBit e.curCF 0 with
    | mk bCF e1 =>
      have hc1 := hcur_pack e e.curCF 0; rw [hCF] at hc1
      cases hPF : e1.packFlagBit e1.curPF 2 with
      | mk bPF e2 =>
        have hc2 := hcur_pack e1 e1.curPF 2; rw [hPF] at hc2
        cases hZF : e2.packFlagBit e2.curZF 6 with
        | mk bZF e3 =>
          have hc3 := hcur_pack e2 e2.curZF 6; rw [hZF] at hc3
          cases hSF : e3.packFlagBit e3.curSF 7 with
          | mk bSF e4 =>
            have hc4 := hcur_pack e3 e3.curSF 7; rw [hSF] at hc4
            cases hOF : e4.packFlagBit e4.curOF 11 with
            | mk bOF e5 =>
              cases hO1 : e5.freshTmp 64 (.op "Iop_Or64" [.tmp bCF, .tmp bPF]) with
              | mk m1 e6 =>
                cases hO2 : e6.freshTmp 64 (.op "Iop_Or64" [.tmp m1, .tmp bZF]) with
                | mk m2 e7 =>
                  cases hO3 : e7.freshTmp 64 (.op "Iop_Or64" [.tmp m2, .tmp bSF]) with
                  | mk m3 e8 =>
                    cases hO4 : e8.freshTmp 64 (.op "Iop_Or64" [.tmp m3, .tmp bOF]) with
                    | mk m4 e9 =>
                      simp only [hCF, hPF, hZF, hSF, hOF, hO1, hO2, hO3, hO4] at hpref ⊢
                      have hp9 : e9.types <+: types := hpref
                      have hp8 : e8.types <+: types := prefix_of_prefix_append (by
                        have : e8.types ++ [64] = e9.types := congrArg (fun p => p.2.types) hO4
                        rwa [this])
                      have hp7 : e7.types <+: types := prefix_of_prefix_append (by
                        have : e7.types ++ [64] = e8.types := congrArg (fun p => p.2.types) hO3
                        rwa [this])
                      have hp6 : e6.types <+: types := prefix_of_prefix_append (by
                        have : e6.types ++ [64] = e7.types := congrArg (fun p => p.2.types) hO2
                        rwa [this])
                      have hp5 : e5.types <+: types := prefix_of_prefix_append (by
                        have : e5.types ++ [64] = e6.types := congrArg (fun p => p.2.types) hO1
                        rwa [this])
                      have hp4 : e4.types <+: types := prefix_of_prefix_append (by
                        have : e4.types ++ [64, 64, 64] = e5.types := (packFlagBit_types e4 e4.curOF 11).symm.trans (congrArg (fun p => p.2.types) hOF)
                        rwa [this])
                      have hp3 : e3.types <+: types := prefix_of_prefix_append (by
                        have : e3.types ++ [64, 64, 64] = e4.types := (packFlagBit_types e3 e3.curSF 7).symm.trans (congrArg (fun p => p.2.types) hSF)
                        rwa [this])
                      have hp2 : e2.types <+: types := prefix_of_prefix_append (by
                        have : e2.types ++ [64, 64, 64] = e3.types := (packFlagBit_types e2 e2.curZF 6).symm.trans (congrArg (fun p => p.2.types) hZF)
                        rwa [this])
                      have hp1 : e1.types <+: types := prefix_of_prefix_append (by
                        have : e1.types ++ [64, 64, 64] = e2.types := (packFlagBit_types e1 e1.curPF 2).symm.trans (congrArg (fun p => p.2.types) hPF)
                        rwa [this])
                      obtain ⟨ev1, hr1, he1, hb0⟩ := packFlagBit_sim (sh := 0) hr hcf (by decide) (by rw [hCF]; exact hp1)
                      rw [hCF] at hr1 hb0
                      have hpf1 : Vex.lookupTemp ev1 e1.curPF = .ok (8, boolNat fl.pf) := by rw [hc1.1]; exact he1.preserve hr hpf
                      obtain ⟨ev2, hr2, he2, hb1⟩ := packFlagBit_sim (sh := 2) hr1 hpf1 (by decide) (by rw [hPF]; exact hp2)
                      rw [hPF] at hr2 hb1
                      have hzf2 : Vex.lookupTemp ev2 e2.curZF = .ok (8, boolNat fl.zf) := by rw [hc2.2.1, hc1.2.1]; exact he2.preserve hr1 (he1.preserve hr hzf)
                      obtain ⟨ev3, hr3, he3, hb2⟩ := packFlagBit_sim (sh := 6) hr2 hzf2 (by decide) (by rw [hZF]; exact hp3)
                      rw [hZF] at hr3 hb2
                      have hsf3 : Vex.lookupTemp ev3 e3.curSF = .ok (8, boolNat fl.sf) := by rw [hc3.2.2.1, hc2.2.2.1, hc1.2.2.1]; exact he3.preserve hr2 (he2.preserve hr1 (he1.preserve hr hsf))
                      obtain ⟨ev4, hr4, he4, hb3⟩ := packFlagBit_sim (sh := 7) hr3 hsf3 (by decide) (by rw [hSF]; exact hp4)
                      rw [hSF] at hr4 hb3
                      have hof4 : Vex.lookupTemp ev4 e4.curOF = .ok (8, boolNat fl.of_) := by rw [hc4.2.2.2, hc3.2.2.2, hc2.2.2.2, hc1.2.2.2]; exact he4.preserve hr3 (he3.preserve hr2 (he2.preserve hr1 (he1.preserve hr hof)))
                      obtain ⟨ev5, hr5, he5, hb4⟩ := packFlagBit_sim (sh := 11) hr4 hof4 (by decide) (by rw [hOF]; exact hp5)
                      rw [hOF] at hr5 hb4
                      have hb0_5 := he5.preserve hr4 (he4.preserve hr3 (he3.preserve hr2 (he2.preserve hr1 hb0)))
                      have hb1_5 := he5.preserve hr4 (he4.preserve hr3 (he3.preserve hr2 hb1))
                      have hb2_5 := he5.preserve hr4 (he4.preserve hr3 hb2)
                      have hb3_5 := he5.preserve hr4 hb3
                      have hlt_b0 : (if fl.cf then 2 ^ 0 else 0) < Vex.bitMod 64 := by cases fl.cf <;> decide
                      have hlt_b1 : (if fl.pf then 2 ^ 2 else 0) < Vex.bitMod 64 := by cases fl.pf <;> decide
                      have hlt_b2 : (if fl.zf then 2 ^ 6 else 0) < Vex.bitMod 64 := by cases fl.zf <;> decide
                      have hlt_b3 : (if fl.sf then 2 ^ 7 else 0) < Vex.bitMod 64 := by cases fl.sf <;> decide
                      have hlt_b4 : (if fl.of_ then 2 ^ 11 else 0) < Vex.bitMod 64 := by cases fl.of_ <;> decide
                      have hlt_m1 := Nat.or_lt_two_pow hlt_b0 hlt_b1
                      have hlt_m2 := Nat.or_lt_two_pow hlt_m1 hlt_b2
                      have hlt_m3 := Nat.or_lt_two_pow hlt_m2 hlt_b3
                      have hlt_m4 := Nat.or_lt_two_pow hlt_m3 hlt_b4
                      obtain ⟨ev6, hr6, he6, hm1⟩ := freshTmp_step hr5 (by rw [hO1]; exact hp6) rfl hlt_m1
                        (evalExpr_op2 (evalExpr_tmp hb0_5) (evalExpr_tmp hb1_5) (evalOp_or64 _ _))
                      rw [hO1] at hr6 hm1
                      obtain ⟨ev7, hr7, he7, hm2⟩ := freshTmp_step hr6 (by rw [hO2]; exact hp7) rfl hlt_m2
                        (evalExpr_op2 (evalExpr_tmp hm1) (evalExpr_tmp (he6.preserve hr5 hb2_5)) (evalOp_or64 _ _))
                      rw [hO2] at hr7 hm2
                      obtain ⟨ev8, hr8, he8, hm3⟩ := freshTmp_step hr7 (by rw [hO3]; exact hp8) rfl hlt_m3
                        (evalExpr_op2 (evalExpr_tmp hm2) (evalExpr_tmp (he7.preserve hr6 (he6.preserve hr5 hb3_5))) (evalOp_or64 _ _))
                      rw [hO3] at hr8 hm3
                      obtain ⟨ev9, hr9, he9, hm4⟩ := freshTmp_step hr8 (by rw [hO4]; exact hp9) rfl hlt_m4
                        (evalExpr_op2 (evalExpr_tmp hm3) (evalExpr_tmp (he8.preserve hr7 (he7.preserve hr6 (he6.preserve hr5 hb4)))) (evalOp_or64 _ _))
                      rw [hO4] at hr9 hm4
                      have hm4_pack : Vex.lookupTemp ev9 m4 = .ok (64, fl.pack) := by rw [packFlags_or_eq fl] at hm4; exact hm4
                      have hr10 := putStmt_sim (offset := Vex.offCCOp) hr9 (by decide) (evalExpr_const rfl (by decide : Vex.ccOpCopy < Vex.bitMod 64))
                        (g' := { g with ccOp := Vex.ccOpCopy }) rfl
                      have hr11 := putStmt_sim (offset := Vex.offCCDep1) hr10 (by decide) (evalExpr_tmp hm4_pack)
                        (g' := { g with ccOp := Vex.ccOpCopy, ccDep1 := fl.pack }) rfl
                      have hle1 : e.types.length ≤ e1.types.length := by
                        have := (packFlagBit_types e e.curCF 0).symm.trans (congrArg (fun p => p.2.types) hCF); rw [← this]; simp
                      have hle2 : e1.types.length ≤ e2.types.length := by
                        have := (packFlagBit_types e1 e1.curPF 2).symm.trans (congrArg (fun p => p.2.types) hPF); rw [← this]; simp
                      have hle3 : e2.types.length ≤ e3.types.length := by
                        have := (packFlagBit_types e2 e2.curZF 6).symm.trans (congrArg (fun p => p.2.types) hZF); rw [← this]; simp
                      have hle4 : e3.types.length ≤ e4.types.length := by
                        have := (packFlagBit_types e3 e3.curSF 7).symm.trans (congrArg (fun p => p.2.types) hSF); rw [← this]; simp
                      have hle5 : e4.types.length ≤ e5.types.length := by
                        have := (packFlagBit_types e4 e4.curOF 11).symm.trans (congrArg (fun p => p.2.types) hOF); rw [← this]; simp
                      have hle6 : e5.types.length ≤ e6.types.length := by
                        have : e5.types ++ [64] = e6.types := congrArg (fun p => p.2.types) hO1; rw [← this]; simp
                      have hle7 : e6.types.length ≤ e7.types.length := by
                        have : e6.types ++ [64] = e7.types := congrArg (fun p => p.2.types) hO2; rw [← this]; simp
                      have hle8 : e7.types.length ≤ e8.types.length := by
                        have : e7.types ++ [64] = e8.types := congrArg (fun p => p.2.types) hO3; rw [← this]; simp
                      have hext_all : EnvExtends e env ev9 :=
                        envExtends_trans hle1 he1 (envExtends_trans hle2 he2 (envExtends_trans hle3 he3
                          (envExtends_trans hle4 he4 (envExtends_trans hle5 he5 (envExtends_trans hle6 he6
                            (envExtends_trans hle7 he7 (envExtends_trans hle8 he8 he9)))))))
                      exact ⟨{ g with ccOp := Vex.ccOpCopy, ccDep1 := fl.pack }, ev9,
                        hr11.congr rfl rfl, hext_all,
                        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                        ⟨show Vex.ccOpCopy < Vex.bitMod 64 from by decide, pack_lt fl, hcc.2.2.1, hcc.2.2.2⟩,
                        pack_evalFlags fl g.ccDep2, trivial⟩

/-! ## `putLow32` combinator lemma -/

theorem putLow32_prefix (e : Emit) (off valTmp : Nat) :
    e.types <+: (e.putLow32 off valTmp).types := by
  simp [Emit.putLow32, Emit.freshTmp, Emit.putStmt, List.append_assoc]

theorem putLow32_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e : Emit} {g0 g g' : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {offset oldVal valTmp x : Nat}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hpref : (e.putLow32 offset valTmp).types <+: types)
    (hnotRip : offset ≠ Vex.offRIP)
    (hrd : g.read offset 64 = .ok oldVal)
    (hold : oldVal < Vex.bitMod 64)
    (hval : Vex.lookupTemp env valTmp = .ok (32, x))
    (hx : x < Vex.bitMod 32)
    (hwr : g.write offset 64 (oldVal / Vex.bitMod 32 * Vex.bitMod 32 + x) = .ok g') :
    ∃ env', EmitRun mode l types (e.putLow32 offset valTmp) g0 g' env' s0 s ∧
      EnvExtends e env env' := by
  unfold Emit.putLow32 at hpref ⊢
  let s1 := e.freshTmp 64 (.get offset 64)
  let s2 := s1.2.freshTmp 64 (.op "Iop_And64" [.tmp s1.1, .const 64 0xffffffff00000000])
  let s3 := s2.2.freshTmp 64 (.op "Iop_32Uto64" [.tmp valTmp])
  let s4 := s3.2.freshTmp 64 (.op "Iop_Or64" [.tmp s2.1, .tmp s3.1])
  have hp4 : s4.2.types <+: types := by simpa [Emit.putStmt] using hpref
  have hp3 : s3.2.types <+: types := prefix_of_prefix_append (by simpa [s4, Emit.freshTmp] using hp4)
  have hp2 : s2.2.types <+: types := prefix_of_prefix_append (by simpa [s3, Emit.freshTmp] using hp3)
  have hp1 : s1.2.types <+: types := prefix_of_prefix_append (by simpa [s2, Emit.freshTmp] using hp2)
  obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl hold (evalExpr_get hrd)
  have hhi_lt : (oldVal &&& 0xffffffff00000000) < Vex.bitMod 64 :=
    Nat.and_lt_two_pow _ (by decide : 0xffffffff00000000 < 2 ^ 64)
  obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl hhi_lt
    (evalExpr_op2 (evalExpr_tmp h1) (evalExpr_const rfl (by decide)) (evalOp_and64 _ _))
  have hx_mod32 : x % Vex.bitMod 32 = x := Nat.mod_eq_of_lt hx
  have hx64 : x < Vex.bitMod 64 := Nat.lt_trans hx (by decide)
  obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp3 rfl hx64
    (evalExpr_op1 (evalExpr_tmp (he2.preserve hr1 (he1.preserve hr hval))) (by rw [evalOp_32Uto64, hx_mod32]))
  have hm_eq : (oldVal &&& 0xffffffff00000000) ||| x = oldVal / Vex.bitMod 32 * Vex.bitMod 32 + x :=
    replaceLow32_eq oldVal x hold hx
  have hm_lt : ((oldVal &&& 0xffffffff00000000) ||| x) < Vex.bitMod 64 := Nat.or_lt_two_pow hhi_lt hx64
  obtain ⟨ev4, hr4, he4, h4⟩ := freshTmp_step hr3 hp4 rfl hm_lt
    (evalExpr_op2 (evalExpr_tmp (he3.preserve hr2 h2)) (evalExpr_tmp h3) (evalOp_or64 _ _))
  rw [hm_eq] at h4
  have hr5 := putStmt_sim hr4 hnotRip (evalExpr_tmp h4) hwr
  exact ⟨ev4, hr5, envExtends_trans (by simp [Emit.freshTmp]) he1
    (envExtends_trans (by simp [Emit.freshTmp]) he2
      (envExtends_trans (by simp [Emit.freshTmp]) he3 he4))⟩

/-! ## `swarPopcount` combinator lemma -/

theorem swarPopcount_prefix {e e' : Emit} {inBits tmpId outId : Nat}
    (h : e.swarPopcount inBits tmpId = .ok (outId, e')) : e.types <+: e'.types := by
  unfold Emit.swarPopcount at h
  have h1 : inBits = 8 ∨ inBits = 32 ∨ inBits = 64 := by
    split at h
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · cases h
  rcases h1 with rfl | rfl | rfl <;> (
    cases h
    simp)

theorem swarPopcount_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e e' : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {inBits tmpId outId a : Nat}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hswar : e.swarPopcount inBits tmpId = .ok (outId, e'))
    (hpref : e'.types <+: types)
    (ha : Vex.lookupTemp env tmpId = .ok (inBits, a))
    (ha_lt : a < Vex.bitMod inBits) :
    ∃ env', EmitRun mode l types e' g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' outId = .ok (8, (BitVec.ofNat inBits a).cpop.toNat) := by
  have hbody : ∀ (em : Emit) (ev : Vex.TempEnv) (x0Id : Nat),
      EmitRun mode l types em g0 g ev s0 s →
      Vex.lookupTemp ev x0Id = .ok (64, a) →
      a < Vex.bitMod 64 →
      (let (s1, em) := em.freshTmp 64 (.op "Iop_Shr64" [.tmp x0Id, .const 8 1])
       let (m1, em) := em.freshTmp 64 (.op "Iop_And64" [.tmp s1, .const 64 0x5555555555555555])
       let (x1, em) := em.freshTmp 64 (.op "Iop_Sub64" [.tmp x0Id, .tmp m1])
       let (a2, em) := em.freshTmp 64 (.op "Iop_And64" [.tmp x1, .const 64 0x3333333333333333])
       let (s2, em) := em.freshTmp 64 (.op "Iop_Shr64" [.tmp x1, .const 8 2])
       let (b2, em) := em.freshTmp 64 (.op "Iop_And64" [.tmp s2, .const 64 0x3333333333333333])
       let (x2, em) := em.freshTmp 64 (.op "Iop_Add64" [.tmp a2, .tmp b2])
       let (s3, em) := em.freshTmp 64 (.op "Iop_Shr64" [.tmp x2, .const 8 4])
       let (a3, em) := em.freshTmp 64 (.op "Iop_Add64" [.tmp x2, .tmp s3])
       let (x3, em) := em.freshTmp 64 (.op "Iop_And64" [.tmp a3, .const 64 0x0f0f0f0f0f0f0f0f])
       let (p4, em) := em.freshTmp 64 (.op "Iop_Mul64" [.tmp x3, .const 64 0x0101010101010101])
       let (x4, em) := em.freshTmp 64 (.op "Iop_Shr64" [.tmp p4, .const 8 56])
       em.freshTmp 8 (.op "Iop_64to8" [.tmp x4])).2.types <+: types →
      ∃ ev',
        let r :=
          let (s1, em) := em.freshTmp 64 (.op "Iop_Shr64" [.tmp x0Id, .const 8 1])
          let (m1, em) := em.freshTmp 64 (.op "Iop_And64" [.tmp s1, .const 64 0x5555555555555555])
          let (x1, em) := em.freshTmp 64 (.op "Iop_Sub64" [.tmp x0Id, .tmp m1])
          let (a2, em) := em.freshTmp 64 (.op "Iop_And64" [.tmp x1, .const 64 0x3333333333333333])
          let (s2, em) := em.freshTmp 64 (.op "Iop_Shr64" [.tmp x1, .const 8 2])
          let (b2, em) := em.freshTmp 64 (.op "Iop_And64" [.tmp s2, .const 64 0x3333333333333333])
          let (x2, em) := em.freshTmp 64 (.op "Iop_Add64" [.tmp a2, .tmp b2])
          let (s3, em) := em.freshTmp 64 (.op "Iop_Shr64" [.tmp x2, .const 8 4])
          let (a3, em) := em.freshTmp 64 (.op "Iop_Add64" [.tmp x2, .tmp s3])
          let (x3, em) := em.freshTmp 64 (.op "Iop_And64" [.tmp a3, .const 64 0x0f0f0f0f0f0f0f0f])
          let (p4, em) := em.freshTmp 64 (.op "Iop_Mul64" [.tmp x3, .const 64 0x0101010101010101])
          let (x4, em) := em.freshTmp 64 (.op "Iop_Shr64" [.tmp p4, .const 8 56])
          em.freshTmp 8 (.op "Iop_64to8" [.tmp x4])
        EmitRun mode l types r.2 g0 g ev' s0 s ∧
        EnvExtends em ev ev' ∧
        Vex.lookupTemp ev' r.1 = .ok (8, swarPopcount64 a) := by
    intro em ev x0Id hrem hx0 ha64 hpr
    let r1 := em.freshTmp 64 (.op "Iop_Shr64" [.tmp x0Id, .const 8 1])
    let r2 := r1.2.freshTmp 64 (.op "Iop_And64" [.tmp r1.1, .const 64 0x5555555555555555])
    let r3 := r2.2.freshTmp 64 (.op "Iop_Sub64" [.tmp x0Id, .tmp r2.1])
    let r4 := r3.2.freshTmp 64 (.op "Iop_And64" [.tmp r3.1, .const 64 0x3333333333333333])
    let r5 := r4.2.freshTmp 64 (.op "Iop_Shr64" [.tmp r3.1, .const 8 2])
    let r6 := r5.2.freshTmp 64 (.op "Iop_And64" [.tmp r5.1, .const 64 0x3333333333333333])
    let r7 := r6.2.freshTmp 64 (.op "Iop_Add64" [.tmp r4.1, .tmp r6.1])
    let r8 := r7.2.freshTmp 64 (.op "Iop_Shr64" [.tmp r7.1, .const 8 4])
    let r9 := r8.2.freshTmp 64 (.op "Iop_Add64" [.tmp r7.1, .tmp r8.1])
    let r10 := r9.2.freshTmp 64 (.op "Iop_And64" [.tmp r9.1, .const 64 0x0f0f0f0f0f0f0f0f])
    let r11 := r10.2.freshTmp 64 (.op "Iop_Mul64" [.tmp r10.1, .const 64 0x0101010101010101])
    let r12 := r11.2.freshTmp 64 (.op "Iop_Shr64" [.tmp r11.1, .const 8 56])
    let r13 := r12.2.freshTmp 8 (.op "Iop_64to8" [.tmp r12.1])
    have hp13 : r13.2.types <+: types := hpr
    have hp12 := prefix_of_prefix_append (by simpa [r13, Emit.freshTmp] using hp13)
    have hp11 := prefix_of_prefix_append (by simpa [r12, Emit.freshTmp] using hp12)
    have hp10 := prefix_of_prefix_append (by simpa [r11, Emit.freshTmp] using hp11)
    have hp9 := prefix_of_prefix_append (by simpa [r10, Emit.freshTmp] using hp10)
    have hp8 := prefix_of_prefix_append (by simpa [r9, Emit.freshTmp] using hp9)
    have hp7 := prefix_of_prefix_append (by simpa [r8, Emit.freshTmp] using hp8)
    have hp6 := prefix_of_prefix_append (by simpa [r7, Emit.freshTmp] using hp7)
    have hp5 := prefix_of_prefix_append (by simpa [r6, Emit.freshTmp] using hp6)
    have hp4 := prefix_of_prefix_append (by simpa [r5, Emit.freshTmp] using hp5)
    have hp3 := prefix_of_prefix_append (by simpa [r4, Emit.freshTmp] using hp4)
    have hp2 := prefix_of_prefix_append (by simpa [r3, Emit.freshTmp] using hp3)
    have hp1 := prefix_of_prefix_append (by simpa [r2, Emit.freshTmp] using hp2)
    obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hrem hp1 rfl (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha64)
      (evalExpr_op2 (evalExpr_tmp hx0) (evalExpr_const rfl (by decide)) (evalOp_shr64 _ 1 (by decide)))
    obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl (Nat.and_lt_two_pow _ (by decide : 0x5555555555555555 < 2 ^ 64))
      (evalExpr_op2 (evalExpr_tmp h1) (evalExpr_const rfl (by decide)) (evalOp_and64 _ _))
    obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp3 rfl (Nat.mod_lt _ (Nat.two_pow_pos 64))
      (evalExpr_op2 (evalExpr_tmp (he2.preserve hr1 (he1.preserve hrem hx0))) (evalExpr_tmp h2) (evalOp_sub64 _ _))
    obtain ⟨ev4, hr4, he4, h4⟩ := freshTmp_step hr3 hp4 rfl (Nat.and_lt_two_pow _ (by decide : 0x3333333333333333 < 2 ^ 64))
      (evalExpr_op2 (evalExpr_tmp h3) (evalExpr_const rfl (by decide)) (evalOp_and64 _ _))
    obtain ⟨ev5, hr5, he5, h5⟩ := freshTmp_step hr4 hp5 rfl (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (Nat.two_pow_pos 64)))
      (evalExpr_op2 (evalExpr_tmp (he4.preserve hr3 h3)) (evalExpr_const rfl (by decide)) (evalOp_shr64 _ 2 (by decide)))
    obtain ⟨ev6, hr6, he6, h6⟩ := freshTmp_step hr5 hp6 rfl (Nat.and_lt_two_pow _ (by decide : 0x3333333333333333 < 2 ^ 64))
      (evalExpr_op2 (evalExpr_tmp h5) (evalExpr_const rfl (by decide)) (evalOp_and64 _ _))
    obtain ⟨ev7, hr7, he7, h7⟩ := freshTmp_step hr6 hp7 rfl (Nat.mod_lt _ (Nat.two_pow_pos 64))
      (evalExpr_op2 (evalExpr_tmp (he6.preserve hr5 (he5.preserve hr4 h4))) (evalExpr_tmp h6) (evalOp_add64 _ _))
    obtain ⟨ev8, hr8, he8, h8⟩ := freshTmp_step hr7 hp8 rfl (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (Nat.two_pow_pos 64)))
      (evalExpr_op2 (evalExpr_tmp h7) (evalExpr_const rfl (by decide)) (evalOp_shr64 _ 4 (by decide)))
    obtain ⟨ev9, hr9, he9, h9⟩ := freshTmp_step hr8 hp9 rfl (Nat.mod_lt _ (Nat.two_pow_pos 64))
      (evalExpr_op2 (evalExpr_tmp (he8.preserve hr7 h7)) (evalExpr_tmp h8) (evalOp_add64 _ _))
    obtain ⟨ev10, hr10, he10, h10⟩ := freshTmp_step hr9 hp10 rfl (Nat.and_lt_two_pow _ (by decide : 0x0f0f0f0f0f0f0f0f < 2 ^ 64))
      (evalExpr_op2 (evalExpr_tmp h9) (evalExpr_const rfl (by decide)) (evalOp_and64 _ _))
    obtain ⟨ev11, hr11, he11, h11⟩ := freshTmp_step hr10 hp11 rfl (Nat.mod_lt _ (Nat.two_pow_pos 64))
      (evalExpr_op2 (evalExpr_tmp h10) (evalExpr_const rfl (by decide)) (evalOp_mul64 _ _))
    obtain ⟨ev12, hr12, he12, h12⟩ := freshTmp_step hr11 hp12 rfl (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (Nat.two_pow_pos 64)))
      (evalExpr_op2 (evalExpr_tmp h11) (evalExpr_const rfl (by decide)) (evalOp_shr64 _ 56 (by decide)))
    obtain ⟨ev13, hr13, he13, h13⟩ := freshTmp_step hr12 hp13 rfl (Nat.mod_lt _ (by decide))
      (evalExpr_op1 (evalExpr_tmp h12) (evalOp_64to8 _))
    have hext : EnvExtends em ev ev13 :=
      envExtends_trans (by simp [Emit.freshTmp]) he1
        (envExtends_trans (by simp [Emit.freshTmp]) he2
          (envExtends_trans (by simp [Emit.freshTmp]) he3
            (envExtends_trans (by simp [Emit.freshTmp]) he4
              (envExtends_trans (by simp [Emit.freshTmp]) he5
                (envExtends_trans (by simp [Emit.freshTmp]) he6
                  (envExtends_trans (by simp [Emit.freshTmp]) he7
                    (envExtends_trans (by simp [Emit.freshTmp]) he8
                      (envExtends_trans (by simp [Emit.freshTmp]) he9
                        (envExtends_trans (by simp [Emit.freshTmp]) he10
                          (envExtends_trans (by simp [Emit.freshTmp]) he11
                            (envExtends_trans (by simp [Emit.freshTmp]) he12 he13)))))))))))
    exact ⟨ev13, hr13, hext, h13⟩
  unfold Emit.swarPopcount at hswar
  have hW : inBits = 8 ∨ inBits = 32 ∨ inBits = 64 := by
    split at hswar
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · cases hswar
  rcases hW with rfl | rfl | rfl
  · cases hswar
    have hp0 : (e.freshTmp 64 (.op "Iop_8Uto64" [.tmp tmpId])).2.types <+: types := by
      have : (e.freshTmp 64 (.op "Iop_8Uto64" [.tmp tmpId])).2.types ++
          [64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 8] <+: types := by
        simpa [Emit.freshTmp, List.append_assoc] using hpref
      exact prefix_of_prefix_append this
    have ha256 : a < 256 := ha_lt
    have ha64 : a < Vex.bitMod 64 := Nat.lt_trans ha_lt (by decide)
    obtain ⟨ev0, hr0, he0, hx0⟩ := freshTmp_step hr hp0 rfl ha64
      (evalExpr_op1 (evalExpr_tmp ha) (by rw [evalOp_8Uto64, Nat.mod_eq_of_lt ha256]))
    obtain ⟨ev', hr', he', hres⟩ := hbody _ ev0 _ hr0 hx0 ha64 hpref
    rw [swarPopcount64_eq a ha64, cpop_ofNat_small 8 a (by decide) ha_lt] at hres
    exact ⟨ev', hr', envExtends_trans (by simp [Emit.freshTmp]) he0 he', hres⟩
  · cases hswar
    have hp0 : (e.freshTmp 64 (.op "Iop_32Uto64" [.tmp tmpId])).2.types <+: types := by
      have : (e.freshTmp 64 (.op "Iop_32Uto64" [.tmp tmpId])).2.types ++
          [64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 8] <+: types := by
        simpa [Emit.freshTmp, List.append_assoc] using hpref
      exact prefix_of_prefix_append this
    have ha64 : a < Vex.bitMod 64 := Nat.lt_trans ha_lt (by decide)
    obtain ⟨ev0, hr0, he0, hx0⟩ := freshTmp_step hr hp0 rfl ha64
      (evalExpr_op1 (evalExpr_tmp ha) (by rw [evalOp_32Uto64, Nat.mod_eq_of_lt ha_lt]))
    obtain ⟨ev', hr', he', hres⟩ := hbody _ ev0 _ hr0 hx0 ha64 hpref
    rw [swarPopcount64_eq a ha64, cpop_ofNat_small 32 a (by decide) ha_lt] at hres
    exact ⟨ev', hr', envExtends_trans (by simp [Emit.freshTmp]) he0 he', hres⟩
  · cases hswar
    obtain ⟨ev', hr', he', hres⟩ := hbody e env tmpId hr ha ha_lt hpref
    rw [swarPopcount64_eq a ha_lt] at hres
    exact ⟨ev', hr', he', hres⟩

/-! ## `emitShift`, `emitCmp`, `emitCarry`, `emitSCarry`, `emitSBorrow` combinator lemmas -/

theorem emitShift_prefix {e e' : Emit} {p : String} {aBits aTmp bBits bTmp outId : Nat}
    (h : e.emitShift p aBits aTmp bBits bTmp = .ok (outId, e')) : e.types <+: e'.types := by
  unfold Emit.emitShift at h
  cases hop : opForWidth p aBits with
  | error err => simp [hop, Except.bind, bind] at h
  | ok opName =>
    simp only [hop, Except.bind, bind] at h
    split at h
    · cases h; simp [Emit.freshTmp, List.append_assoc]
    · cases h; simp [Emit.freshTmp, List.append_assoc]
    · cases h; simp [Emit.freshTmp, List.append_assoc]
    · cases h

private theorem and_mask_lt (v w : Nat) (hw : w = 8 ∨ w = 32 ∨ w = 64) :
    v &&& (w - 1) < w ∧ (v < w → v &&& (w - 1) = v) := by
  rcases hw with rfl | rfl | rfl
  · constructor
    · exact Nat.and_lt_two_pow v (by decide : 7 < 2 ^ 3)
    · intro h
      have h1 : v &&& (2 ^ 3 - 1) = v % 2 ^ 3 := Nat.and_two_pow_sub_one_eq_mod v 3
      simpa [Nat.mod_eq_of_lt h] using h1
  · constructor
    · exact Nat.and_lt_two_pow v (by decide : 31 < 2 ^ 5)
    · intro h
      have h1 : v &&& (2 ^ 5 - 1) = v % 2 ^ 5 := Nat.and_two_pow_sub_one_eq_mod v 5
      simpa [Nat.mod_eq_of_lt h] using h1
  · constructor
    · exact Nat.and_lt_two_pow v (by decide : 63 < 2 ^ 6)
    · intro h
      have h1 : v &&& (2 ^ 6 - 1) = v % 2 ^ 6 := Nat.and_two_pow_sub_one_eq_mod v 6
      simpa [Nat.mod_eq_of_lt h] using h1

theorem emitShift_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e e' : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {opPrefix : String} {aBits aTmp bBits bTmp outId a b : Nat}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hsh : e.emitShift opPrefix aBits aTmp bBits bTmp = .ok (outId, e'))
    (hpref : e'.types <+: types)
    (hop : opPrefix = "Iop_Shr" ∨ opPrefix = "Iop_Shl")
    (ha : Vex.lookupTemp env aTmp = .ok (aBits, a))
    (hb : Vex.lookupTemp env bTmp = .ok (bBits, b))
    (ha_lt : a < Vex.bitMod aBits) (hb_lt : b < Vex.bitMod bBits) :
    ∃ env', EmitRun mode l types e' g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' outId = .ok (aBits,
        if opPrefix == "Iop_Shr" then (if b < aBits then a / 2 ^ b else 0)
        else (if b < aBits then a * 2 ^ b % Vex.bitMod aBits else 0)) := by
  have htail : ∀ (em : Emit) (ev : Vex.TempEnv) (inR b8Id : Nat) (opName : String),
      EmitRun mode l types em g0 g ev s0 s →
      aBits = 8 ∨ aBits = 32 ∨ aBits = 64 →
      opName = opPrefix ++ (if aBits == 8 then "8" else if aBits == 32 then "32" else "64") →
      Vex.lookupTemp ev aTmp = .ok (aBits, a) →
      Vex.lookupTemp ev inR = .ok (1, if b < aBits then 1 else 0) →
      Vex.lookupTemp ev b8Id = .ok (8, b % 256) →
      (let (amt, em) := em.freshTmp 8 (.op "Iop_And8" [.tmp b8Id, .const 8 (aBits - 1)])
       let (shifted, em) := em.freshTmp aBits (.op opName [.tmp aTmp, .tmp amt])
       em.freshTmp aBits (.ite (.tmp inR) (.tmp shifted) (.const aBits 0))).2.types <+: types →
      ∃ ev',
        let r :=
          let (amt, em) := em.freshTmp 8 (.op "Iop_And8" [.tmp b8Id, .const 8 (aBits - 1)])
          let (shifted, em) := em.freshTmp aBits (.op opName [.tmp aTmp, .tmp amt])
          em.freshTmp aBits (.ite (.tmp inR) (.tmp shifted) (.const aBits 0))
        EmitRun mode l types r.2 g0 g ev' s0 s ∧
        EnvExtends em ev ev' ∧
        Vex.lookupTemp ev' r.1 = .ok (aBits,
          if opPrefix == "Iop_Shr" then (if b < aBits then a / 2 ^ b else 0)
          else (if b < aBits then a * 2 ^ b % Vex.bitMod aBits else 0)) := by
    intro em ev inR b8Id opName hrem haW hopN ha' hinR hb8 hpr
    have hmask := and_mask_lt (b % 256) aBits haW
    have hvalidA : Vex.validWidth aBits = true := by rcases haW with rfl | rfl | rfl <;> rfl
    have haSub_lt : aBits - 1 < Vex.bitMod 8 := by rcases haW with rfl | rfl | rfl <;> decide
    have hamt_lt8 : ((b % 256) &&& (aBits - 1)) < Vex.bitMod 8 :=
      Nat.lt_trans hmask.1 (by rcases haW with rfl | rfl | rfl <;> decide)
    let t1 := em.freshTmp 8 (.op "Iop_And8" [.tmp b8Id, .const 8 (aBits - 1)])
    let t2 := t1.2.freshTmp aBits (.op opName [.tmp aTmp, .tmp t1.1])
    let t3 := t2.2.freshTmp aBits (.ite (.tmp inR) (.tmp t2.1) (.const aBits 0))
    have hp3 : t3.2.types <+: types := hpr
    have hp2 := prefix_of_prefix_append (by simpa [t3, Emit.freshTmp] using hp3)
    have hp1 := prefix_of_prefix_append (by simpa [t2, Emit.freshTmp] using hp2)
    obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hrem hp1 rfl hamt_lt8
      (evalExpr_op2 (evalExpr_tmp hb8) (evalExpr_const rfl haSub_lt) (evalOp_and8 _ _))
    let shVal := if opPrefix == "Iop_Shr" then a / 2 ^ ((b % 256) &&& (aBits - 1))
                 else (a * 2 ^ ((b % 256) &&& (aBits - 1))) % Vex.bitMod aBits
    have hshVal_lt : shVal < Vex.bitMod aBits := by
      dsimp only [shVal]
      cases (opPrefix == "Iop_Shr")
      · exact Nat.mod_lt _ (Nat.two_pow_pos aBits)
      · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha_lt
    have hop_eval : Vex.evalOp opName [(aBits, a), (8, (b % 256) &&& (aBits - 1))] = .ok (aBits, shVal) := by
      subst hopN
      rcases hop with rfl | rfl <;> rcases haW with rfl | rfl | rfl
      · exact evalOp_shr8 _ _ hmask.1
      · exact evalOp_shr32 _ _ hmask.1
      · exact evalOp_shr64 _ _ hmask.1
      · exact evalOp_shl8 _ _ hmask.1
      · exact evalOp_shl32 _ _ hmask.1
      · exact evalOp_shl64 _ _ hmask.1
    obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 hvalidA hshVal_lt
      (evalExpr_op2 (evalExpr_tmp (he1.preserve hrem ha')) (evalExpr_tmp h1) hop_eval)
    have hite_val : (if (if b < aBits then 1 else 0) == 1 then shVal else 0) =
        if opPrefix == "Iop_Shr" then (if b < aBits then a / 2 ^ b else 0)
        else (if b < aBits then a * 2 ^ b % Vex.bitMod aBits else 0) := by
      by_cases hblt : b < aBits
      · have hb256 : b % 256 = b := Nat.mod_eq_of_lt (by rcases haW with rfl | rfl | rfl <;> omega)
        have hm : (b % 256) &&& (aBits - 1) = b :=
          (hmask.2 (by rw [hb256]; exact hblt)).trans hb256
        rcases hop with rfl | rfl <;> simp [hblt, shVal, hm]
      · rcases hop with rfl | rfl <;> simp [hblt]
    have hite_lt : (if (if b < aBits then 1 else 0) == 1 then shVal else 0) < Vex.bitMod aBits := by
      by_cases h : b < aBits
      · simpa [h] using hshVal_lt
      · simp [h, Vex.bitMod]; exact Nat.two_pow_pos aBits
    obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp3 hvalidA hite_lt
      (evalExpr_ite (evalExpr_tmp (he2.preserve hr1 (he1.preserve hrem hinR)))
        (evalExpr_tmp h2) (evalExpr_const hvalidA (by unfold Vex.bitMod; exact Nat.two_pow_pos aBits)))
    rw [hite_val] at h3
    exact ⟨ev3, hr3, envExtends_trans (by simp [Emit.freshTmp]) he1
      (envExtends_trans (by simp [Emit.freshTmp]) he2 he3), h3⟩
  unfold Emit.emitShift at hsh
  cases hopW : opForWidth opPrefix aBits with
  | error err => simp [hopW, Except.bind, bind] at hsh
  | ok opName =>
    simp only [hopW, Except.bind, bind] at hsh
    have hW := opForWidth_ok hopW
    have haW : aBits = 8 ∨ aBits = 32 ∨ aBits = 64 := by
      rcases hW with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    have hopN : opName = opPrefix ++ (if aBits == 8 then "8" else if aBits == 32 then "32" else "64") := by
      rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have ha_lt32 : aBits < Vex.bitMod 32 := by rcases haW with rfl | rfl | rfl <;> decide
    have ha_lt64 : aBits < Vex.bitMod 64 := by rcases haW with rfl | rfl | rfl <;> decide
    have hcmp1_lt : (if b < aBits then 1 else 0) < Vex.bitMod 1 := by
      by_cases h : b < aBits <;> simp [h, Vex.bitMod]
    split at hsh
    · cases hsh
      let s1 := e.freshTmp 32 (.op "Iop_8Uto32" [.tmp bTmp])
      let s2 := s1.2.freshTmp 1 (.op "Iop_CmpLT32U" [.tmp s1.1, .const 32 aBits])
      have hp2 : s2.2.types <+: types := by
        have : s2.2.types ++ [8, aBits, aBits] <+: types := by
          simpa [s2, s1, Emit.freshTmp, List.append_assoc] using hpref
        exact prefix_of_prefix_append this
      have hp1 : s1.2.types <+: types := prefix_of_prefix_append (by simpa [s2, Emit.freshTmp] using hp2)
      have hb256_lt : b < 256 := hb_lt
      obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl (Nat.lt_trans hb_lt (by decide))
        (evalExpr_op1 (evalExpr_tmp hb) (by rw [evalOp_8Uto32, Nat.mod_eq_of_lt hb256_lt]))
      obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl hcmp1_lt
        (evalExpr_op2 (evalExpr_tmp h1) (evalExpr_const rfl ha_lt32) (evalOp_cmpLT32U _ _))
      have hb256 : Vex.lookupTemp ev2 bTmp = .ok (8, b % 256) := by
        rw [Nat.mod_eq_of_lt hb256_lt]; exact he2.preserve hr1 (he1.preserve hr hb)
      obtain ⟨ev3, hr3, he3, h3⟩ := htail s2.2 ev2 s2.1 bTmp opName hr2 haW hopN
        (he2.preserve hr1 (he1.preserve hr ha)) h2 hb256 hpref
      exact ⟨ev3, hr3, envExtends_trans (by simp [Emit.freshTmp]) he1
        (envExtends_trans (by simp [s2, s1, Emit.freshTmp]) he2 he3), h3⟩
    · cases hsh
      let s1 := e.freshTmp 1 (.op "Iop_CmpLT32U" [.tmp bTmp, .const 32 aBits])
      let s2 := s1.2.freshTmp 8 (.op "Iop_32to8" [.tmp bTmp])
      have hp2 : s2.2.types <+: types := by
        have : s2.2.types ++ [8, aBits, aBits] <+: types := by
          simpa [s2, s1, Emit.freshTmp, List.append_assoc] using hpref
        exact prefix_of_prefix_append this
      have hp1 : s1.2.types <+: types := prefix_of_prefix_append (by simpa [s2, Emit.freshTmp] using hp2)
      obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl hcmp1_lt
        (evalExpr_op2 (evalExpr_tmp hb) (evalExpr_const rfl ha_lt32) (evalOp_cmpLT32U _ _))
      obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl (Nat.mod_lt b (by decide))
        (evalExpr_op1 (evalExpr_tmp (he1.preserve hr hb)) (evalOp_32to8 _))
      obtain ⟨ev3, hr3, he3, h3⟩ := htail s2.2 ev2 s1.1 s2.1 opName hr2 haW hopN
        (he2.preserve hr1 (he1.preserve hr ha)) (he2.preserve hr1 h1) h2 hpref
      exact ⟨ev3, hr3, envExtends_trans (by simp [Emit.freshTmp]) he1
        (envExtends_trans (by simp [s2, s1, Emit.freshTmp]) he2 he3), h3⟩
    · cases hsh
      let s1 := e.freshTmp 1 (.op "Iop_CmpLT64U" [.tmp bTmp, .const 64 aBits])
      let s2 := s1.2.freshTmp 8 (.op "Iop_64to8" [.tmp bTmp])
      have hp2 : s2.2.types <+: types := by
        have : s2.2.types ++ [8, aBits, aBits] <+: types := by
          simpa [s2, s1, Emit.freshTmp, List.append_assoc] using hpref
        exact prefix_of_prefix_append this
      have hp1 : s1.2.types <+: types := prefix_of_prefix_append (by simpa [s2, Emit.freshTmp] using hp2)
      obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl hcmp1_lt
        (evalExpr_op2 (evalExpr_tmp hb) (evalExpr_const rfl ha_lt64) (evalOp_cmpLT64U _ _))
      obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl (Nat.mod_lt b (by decide))
        (evalExpr_op1 (evalExpr_tmp (he1.preserve hr hb)) (evalOp_64to8 _))
      obtain ⟨ev3, hr3, he3, h3⟩ := htail s2.2 ev2 s1.1 s2.1 opName hr2 haW hopN
        (he2.preserve hr1 (he1.preserve hr ha)) (he2.preserve hr1 h1) h2 hpref
      exact ⟨ev3, hr3, envExtends_trans (by simp [Emit.freshTmp]) he1
        (envExtends_trans (by simp [s2, s1, Emit.freshTmp]) he2 he3), h3⟩
    · cases hsh

theorem emitCmp_prefix {e e' : Emit} {kind : String} {bits aTmp bTmp outId : Nat}
    (h : e.emitCmp kind bits aTmp bTmp = .ok (outId, e')) : e.types <+: e'.types := by
  unfold Emit.emitCmp at h
  split at h <;> cases h <;> simp

private theorem sext8to32_toInt (x : Nat) (hx : x < 256) :
    (BitVec.ofNat 32 (if x < 128 then x else Vex.bitMod 32 - 256 + x)).toInt =
      (BitVec.ofNat 8 x).toInt := by
  simp only [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  by_cases h : x < 128
  · simp only [h, ↓reduceIte, show x % 2 ^ 32 = x from Nat.mod_eq_of_lt (by omega),
      show 2 * x < 2 ^ 32 by omega, show 2 * x < 2 ^ 8 by omega]
  · simp only [h, ↓reduceIte, Vex.bitMod]
    have hlt : 2 ^ 32 - 256 + x < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    simp only [show ¬(2 * (2 ^ 32 - 256 + x) < 2 ^ 32) by omega,
      show ¬(2 * x < 2 ^ 8) by omega, ↓reduceIte]
    omega

theorem emitCmp_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e e' : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {kind : String} {bits aTmp bTmp outId a b : Nat}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hcmp : e.emitCmp kind bits aTmp bTmp = .ok (outId, e'))
    (hpref : e'.types <+: types)
    (ha : Vex.lookupTemp env aTmp = .ok (bits, a))
    (hb : Vex.lookupTemp env bTmp = .ok (bits, b))
    (ha_lt : a < Vex.bitMod bits) (hb_lt : b < Vex.bitMod bits) :
    ∃ env' res, EmitRun mode l types e' g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' outId = .ok (8, res) ∧
      res < 2 ∧
      (kind = "EQ" → res = if a = b then 1 else 0) ∧
      (kind = "NE" → res = if a = b then 0 else 1) ∧
      (kind = "LTU" → res = if a < b then 1 else 0) ∧
      (kind = "LTS" → res = if (BitVec.ofNat bits a).toInt < (BitVec.ofNat bits b).toInt then 1 else 0) := by
  have hfinish : ∀ (em : Emit) (ev : Vex.TempEnv) (c1 : Nat) (p : Bool),
      EmitRun mode l types em g0 g ev s0 s →
      Vex.lookupTemp ev c1 = .ok (1, boolNat p) →
      (em.freshTmp 8 (.op "Iop_1Uto8" [.tmp c1])).2.types <+: types →
      ∃ ev', EmitRun mode l types (em.freshTmp 8 (.op "Iop_1Uto8" [.tmp c1])).2 g0 g ev' s0 s ∧
        EnvExtends em ev ev' ∧
        Vex.lookupTemp ev' (em.freshTmp 8 (.op "Iop_1Uto8" [.tmp c1])).1 = .ok (8, boolNat p) := by
    intro em ev c1 p hrem hc1 hpr
    have hmod2 : boolNat p % 2 = boolNat p := Nat.mod_eq_of_lt (boolNat_lt2 p)
    exact freshTmp_step hrem hpr rfl (boolNat_lt256 p)
      (evalExpr_op1 (evalExpr_tmp hc1) (by rw [evalOp_1Uto8, hmod2]))
  unfold Emit.emitCmp at hcmp
  split at hcmp
  · -- EQ 8
    cases hcmp
    have hp1 : (e.freshTmp 1 (.op "Iop_CmpEQ8" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    obtain ⟨ev1, hr1, he1, hc1⟩ := freshTmp_step hr hp1 rfl (boolNat_lt2 (a == b))
      (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_cmpEQ8 a b))
    obtain ⟨ev2, hr2, he2, hres⟩ := hfinish _ ev1 _ (a == b) hr1 hc1 hpref
    refine ⟨ev2, boolNat (a == b), hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2,
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : a = b <;> simp [h, boolNat]
  · -- EQ 32
    cases hcmp
    have hp1 : (e.freshTmp 1 (.op "Iop_CmpEQ32" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    obtain ⟨ev1, hr1, he1, hc1⟩ := freshTmp_step hr hp1 rfl (boolNat_lt2 (a == b))
      (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_cmpEQ32 a b))
    obtain ⟨ev2, hr2, he2, hres⟩ := hfinish _ ev1 _ (a == b) hr1 hc1 hpref
    refine ⟨ev2, boolNat (a == b), hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2,
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : a = b <;> simp [h, boolNat]
  · -- EQ 64
    cases hcmp
    have hp1 : (e.freshTmp 1 (.op "Iop_CmpEQ64" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    obtain ⟨ev1, hr1, he1, hc1⟩ := freshTmp_step hr hp1 rfl (boolNat_lt2 (a == b))
      (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_cmpEQ64 a b))
    obtain ⟨ev2, hr2, he2, hres⟩ := hfinish _ ev1 _ (a == b) hr1 hc1 hpref
    refine ⟨ev2, boolNat (a == b), hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2,
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : a = b <;> simp [h, boolNat]
  · -- NE 8
    cases hcmp
    have hp1 : (e.freshTmp 1 (.op "Iop_CmpNE8" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    obtain ⟨ev1, hr1, he1, hc1⟩ := freshTmp_step hr hp1 rfl (boolNat_lt2 (a != b))
      (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_cmpNE8 a b))
    obtain ⟨ev2, hr2, he2, hres⟩ := hfinish _ ev1 _ (a != b) hr1 hc1 hpref
    refine ⟨ev2, boolNat (a != b), hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2,
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : a = b <;> simp [h, boolNat]
  · -- NE 32
    cases hcmp
    have hp1 : (e.freshTmp 1 (.op "Iop_CmpNE32" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    obtain ⟨ev1, hr1, he1, hc1⟩ := freshTmp_step hr hp1 rfl (boolNat_lt2 (a != b))
      (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_cmpNE32 a b))
    obtain ⟨ev2, hr2, he2, hres⟩ := hfinish _ ev1 _ (a != b) hr1 hc1 hpref
    refine ⟨ev2, boolNat (a != b), hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2,
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : a = b <;> simp [h, boolNat]
  · -- NE 64
    cases hcmp
    have hp1 : (e.freshTmp 1 (.op "Iop_CmpNE64" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    obtain ⟨ev1, hr1, he1, hc1⟩ := freshTmp_step hr hp1 rfl (boolNat_lt2 (a != b))
      (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_cmpNE64 a b))
    obtain ⟨ev2, hr2, he2, hres⟩ := hfinish _ ev1 _ (a != b) hr1 hc1 hpref
    refine ⟨ev2, boolNat (a != b), hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2,
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : a = b <;> simp [h, boolNat]
  · -- LTU 8
    cases hcmp
    let c1 := e.freshTmp 32 (.op "Iop_8Uto32" [.tmp aTmp])
    let c2 := c1.2.freshTmp 32 (.op "Iop_8Uto32" [.tmp bTmp])
    let c3 := c2.2.freshTmp 1 (.op "Iop_CmpLT32U" [.tmp c1.1, .tmp c2.1])
    have hp3 : c3.2.types <+: types := prefix_of_prefix_append hpref
    have hp2 : c2.2.types <+: types := prefix_of_prefix_append hp3
    have hp1 : c1.2.types <+: types := prefix_of_prefix_append hp2
    have ha256 : a < 256 := ha_lt
    have hb256 : b < 256 := hb_lt
    obtain ⟨ev1, hr1, he1, ha32⟩ := freshTmp_step hr hp1 rfl (Nat.lt_trans ha_lt (by decide))
      (evalExpr_op1 (evalExpr_tmp ha) (by rw [evalOp_8Uto32, Nat.mod_eq_of_lt ha256]))
    obtain ⟨ev2, hr2, he2, hb32⟩ := freshTmp_step hr1 hp2 rfl (Nat.lt_trans hb_lt (by decide))
      (evalExpr_op1 (evalExpr_tmp (he1.preserve hr hb)) (by rw [evalOp_8Uto32, Nat.mod_eq_of_lt hb256]))
    have hlt_bn : (if a < b then 1 else 0) = boolNat (decide (a < b)) := by by_cases h : a < b <;> simp [h, boolNat]
    obtain ⟨ev3, hr3, he3, hc1⟩ := freshTmp_step hr2 hp3 rfl (boolNat_lt2 (decide (a < b)))
      (evalExpr_op2 (evalExpr_tmp (he2.preserve hr1 ha32)) (evalExpr_tmp hb32) (by rw [evalOp_cmpLT32U, hlt_bn]))
    obtain ⟨ev4, hr4, he4, hres⟩ := hfinish _ ev3 _ (decide (a < b)) hr3 hc1 hpref
    refine ⟨ev4, boolNat (decide (a < b)), hr4,
      envExtends_trans (by simp [Emit.freshTmp]) he1 (envExtends_trans (by simp [Emit.freshTmp]) he2
        (envExtends_trans (by simp [Emit.freshTmp]) he3 he4)),
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : a < b <;> simp [h, boolNat]
  · -- LTU 32
    cases hcmp
    have hp1 : (e.freshTmp 1 (.op "Iop_CmpLT32U" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    have hlt_bn : (if a < b then 1 else 0) = boolNat (decide (a < b)) := by by_cases h : a < b <;> simp [h, boolNat]
    obtain ⟨ev1, hr1, he1, hc1⟩ := freshTmp_step hr hp1 rfl (boolNat_lt2 (decide (a < b)))
      (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (by rw [evalOp_cmpLT32U, hlt_bn]))
    obtain ⟨ev2, hr2, he2, hres⟩ := hfinish _ ev1 _ (decide (a < b)) hr1 hc1 hpref
    refine ⟨ev2, boolNat (decide (a < b)), hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2,
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : a < b <;> simp [h, boolNat]
  · -- LTU 64
    cases hcmp
    have hp1 : (e.freshTmp 1 (.op "Iop_CmpLT64U" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    have hlt_bn : (if a < b then 1 else 0) = boolNat (decide (a < b)) := by by_cases h : a < b <;> simp [h, boolNat]
    obtain ⟨ev1, hr1, he1, hc1⟩ := freshTmp_step hr hp1 rfl (boolNat_lt2 (decide (a < b)))
      (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (by rw [evalOp_cmpLT64U, hlt_bn]))
    obtain ⟨ev2, hr2, he2, hres⟩ := hfinish _ ev1 _ (decide (a < b)) hr1 hc1 hpref
    refine ⟨ev2, boolNat (decide (a < b)), hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2,
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : a < b <;> simp [h, boolNat]
  · -- LTS 8
    cases hcmp
    let c1 := e.freshTmp 32 (.op "Iop_8Sto32" [.tmp aTmp])
    let c2 := c1.2.freshTmp 32 (.op "Iop_8Sto32" [.tmp bTmp])
    let c3 := c2.2.freshTmp 1 (.op "Iop_CmpLT32S" [.tmp c1.1, .tmp c2.1])
    have hp3 : c3.2.types <+: types := prefix_of_prefix_append hpref
    have hp2 : c2.2.types <+: types := prefix_of_prefix_append hp3
    have hp1 : c1.2.types <+: types := prefix_of_prefix_append hp2
    let sa := if a < 128 then a else Vex.bitMod 32 - 256 + a
    let sb := if b < 128 then b else Vex.bitMod 32 - 256 + b
    have hsa : sa < Vex.bitMod 32 := by
      dsimp only [sa]; by_cases h : a < 128 <;> simp only [h, ↓reduceIte, Vex.bitMod] at ha_lt ⊢ <;> omega
    have hsb : sb < Vex.bitMod 32 := by
      dsimp only [sb]; by_cases h : b < 128 <;> simp only [h, ↓reduceIte, Vex.bitMod] at hb_lt ⊢ <;> omega
    obtain ⟨ev1, hr1, he1, ha32⟩ := freshTmp_step hr hp1 rfl hsa
      (evalExpr_op1 (evalExpr_tmp ha) (evalOp_8Sto32 a))
    obtain ⟨ev2, hr2, he2, hb32⟩ := freshTmp_step hr1 hp2 rfl hsb
      (evalExpr_op1 (evalExpr_tmp (he1.preserve hr hb)) (evalOp_8Sto32 b))
    let p := decide ((BitVec.ofNat 8 a).toInt < (BitVec.ofNat 8 b).toInt)
    have hlts_bn : (if (BitVec.ofNat 32 sa).toInt < (BitVec.ofNat 32 sb).toInt then 1 else 0) = boolNat p := by
      rw [sext8to32_toInt a ha_lt, sext8to32_toInt b hb_lt]
      by_cases h : (BitVec.ofNat 8 a).toInt < (BitVec.ofNat 8 b).toInt <;> simp [p, h, boolNat]
    obtain ⟨ev3, hr3, he3, hc1⟩ := freshTmp_step hr2 hp3 rfl (boolNat_lt2 p)
      (evalExpr_op2 (evalExpr_tmp (he2.preserve hr1 ha32)) (evalExpr_tmp hb32) (by rw [evalOp_cmpLT32S, hlts_bn]))
    obtain ⟨ev4, hr4, he4, hres⟩ := hfinish _ ev3 _ p hr3 hc1 hpref
    refine ⟨ev4, boolNat p, hr4,
      envExtends_trans (by simp [Emit.freshTmp]) he1 (envExtends_trans (by simp [Emit.freshTmp]) he2
        (envExtends_trans (by simp [Emit.freshTmp]) he3 he4)),
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : (BitVec.ofNat 8 a).toInt < (BitVec.ofNat 8 b).toInt <;> simp [p, h, boolNat]
  · -- LTS 32
    cases hcmp
    have hp1 : (e.freshTmp 1 (.op "Iop_CmpLT32S" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    let p := decide ((BitVec.ofNat 32 a).toInt < (BitVec.ofNat 32 b).toInt)
    have hlts_bn : (if (BitVec.ofNat 32 a).toInt < (BitVec.ofNat 32 b).toInt then 1 else 0) = boolNat p := by
      by_cases h : (BitVec.ofNat 32 a).toInt < (BitVec.ofNat 32 b).toInt <;> simp [p, h, boolNat]
    obtain ⟨ev1, hr1, he1, hc1⟩ := freshTmp_step hr hp1 rfl (boolNat_lt2 p)
      (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (by rw [evalOp_cmpLT32S, hlts_bn]))
    obtain ⟨ev2, hr2, he2, hres⟩ := hfinish _ ev1 _ p hr1 hc1 hpref
    refine ⟨ev2, boolNat p, hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2,
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : (BitVec.ofNat 32 a).toInt < (BitVec.ofNat 32 b).toInt <;> simp [p, h, boolNat]
  · -- LTS 64
    cases hcmp
    have hp1 : (e.freshTmp 1 (.op "Iop_CmpLT64S" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
      prefix_of_prefix_append (by simpa [Emit.freshTmp] using hpref)
    let p := decide ((BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt)
    have hlts_bn : (if (BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt then 1 else 0) = boolNat p := by
      by_cases h : (BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt <;> simp [p, h, boolNat]
    obtain ⟨ev1, hr1, he1, hc1⟩ := freshTmp_step hr hp1 rfl (boolNat_lt2 p)
      (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (by rw [evalOp_cmpLT64S, hlts_bn]))
    obtain ⟨ev2, hr2, he2, hres⟩ := hfinish _ ev1 _ p hr1 hc1 hpref
    refine ⟨ev2, boolNat p, hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2,
      hres, boolNat_lt2 _, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> try (simp at hk; done)
    by_cases h : (BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt <;> simp [p, h, boolNat]
  · cases hcmp

theorem emitCarry_prefix {e e' : Emit} {bits aTmp bTmp outId : Nat}
    (h : e.emitCarry bits aTmp bTmp = .ok (outId, e')) : e.types <+: e'.types := by
  unfold Emit.emitCarry at h
  cases hop : opForWidth "Iop_Add" bits with
  | error err => simp [hop, Except.bind, bind] at h
  | ok addOp =>
    simp only [hop, Except.bind, bind] at h
    exact List.IsPrefix.trans (by simp [Emit.freshTmp]) (emitCmp_prefix h)

theorem emitCarry_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e e' : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {bits aTmp bTmp outId a b : Nat}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hcar : e.emitCarry bits aTmp bTmp = .ok (outId, e'))
    (hpref : e'.types <+: types)
    (ha : Vex.lookupTemp env aTmp = .ok (bits, a))
    (hb : Vex.lookupTemp env bTmp = .ok (bits, b))
    (ha_lt : a < Vex.bitMod bits) (hb_lt : b < Vex.bitMod bits) :
    ∃ env', EmitRun mode l types e' g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' outId = .ok (8, if Vex.bitMod bits ≤ a + b then 1 else 0) := by
  unfold Emit.emitCarry at hcar
  cases hop : opForWidth "Iop_Add" bits with
  | error err => simp [hop, Except.bind, bind] at hcar
  | ok addOp =>
    simp only [hop, Except.bind, bind] at hcar
    rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp1 : (e.freshTmp 8 (.op "Iop_Add8" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
        List.IsPrefix.trans (emitCmp_prefix hcar) hpref
      obtain ⟨ev1, hr1, he1, hsum⟩ := freshTmp_step hr hp1 rfl (Nat.mod_lt _ (by decide))
        (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_add8 a b))
      obtain ⟨ev2, res, hr2, he2, hres, _, _, _, hltu, _⟩ :=
        emitCmp_sim hr1 hcar hpref hsum (he1.preserve hr ha) (Nat.mod_lt _ (by decide)) ha_lt
      have hlt_eq := hltu rfl
      have hiff := carry_iff 8 a b ha_lt hb_lt
      have hres_eq : res = if Vex.bitMod 8 ≤ a + b then 1 else 0 := by
        rw [hlt_eq]; unfold Vex.bitMod
        by_cases h : 2 ^ 8 ≤ a + b
        · simp [h, hiff.mpr h]
        · simp [h, show ¬((a + b) % 2 ^ 8 < a) from fun hc => h (hiff.mp hc)]
      rw [hres_eq] at hres
      exact ⟨ev2, hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2, hres⟩
    · have hp1 : (e.freshTmp 32 (.op "Iop_Add32" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
        List.IsPrefix.trans (emitCmp_prefix hcar) hpref
      obtain ⟨ev1, hr1, he1, hsum⟩ := freshTmp_step hr hp1 rfl (Nat.mod_lt _ (Nat.two_pow_pos 32))
        (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_add32 a b))
      obtain ⟨ev2, res, hr2, he2, hres, _, _, _, hltu, _⟩ :=
        emitCmp_sim hr1 hcar hpref hsum (he1.preserve hr ha) (Nat.mod_lt _ (Nat.two_pow_pos 32)) ha_lt
      have hlt_eq := hltu rfl
      have hiff := carry_iff 32 a b ha_lt hb_lt
      have hres_eq : res = if Vex.bitMod 32 ≤ a + b then 1 else 0 := by
        rw [hlt_eq]; unfold Vex.bitMod
        by_cases h : 2 ^ 32 ≤ a + b
        · simp [h, hiff.mpr h]
        · simp [h, show ¬((a + b) % 2 ^ 32 < a) from fun hc => h (hiff.mp hc)]
      rw [hres_eq] at hres
      exact ⟨ev2, hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2, hres⟩
    · have hp1 : (e.freshTmp 64 (.op "Iop_Add64" [.tmp aTmp, .tmp bTmp])).2.types <+: types :=
        List.IsPrefix.trans (emitCmp_prefix hcar) hpref
      obtain ⟨ev1, hr1, he1, hsum⟩ := freshTmp_step hr hp1 rfl (Nat.mod_lt _ (Nat.two_pow_pos 64))
        (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_add64 a b))
      obtain ⟨ev2, res, hr2, he2, hres, _, _, _, hltu, _⟩ :=
        emitCmp_sim hr1 hcar hpref hsum (he1.preserve hr ha) (Nat.mod_lt _ (Nat.two_pow_pos 64)) ha_lt
      have hlt_eq := hltu rfl
      have hiff := carry_iff 64 a b ha_lt hb_lt
      have hres_eq : res = if Vex.bitMod 64 ≤ a + b then 1 else 0 := by
        rw [hlt_eq]; unfold Vex.bitMod
        by_cases h : 2 ^ 64 ≤ a + b
        · simp [h, hiff.mpr h]
        · simp [h, show ¬((a + b) % 2 ^ 64 < a) from fun hc => h (hiff.mp hc)]
      rw [hres_eq] at hres
      exact ⟨ev2, hr2, envExtends_trans (by simp [Emit.freshTmp]) he1 he2, hres⟩

theorem emitSCarry_prefix {e e' : Emit} {bits aTmp bTmp outId : Nat}
    (h : e.emitSCarry bits aTmp bTmp = .ok (outId, e')) : e.types <+: e'.types := by
  unfold Emit.emitSCarry at h
  cases hop : opForWidth "Iop_Add" bits with
  | error err => simp [hop, Except.bind, bind] at h
  | ok addOp =>
    rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      simp only [opForWidth, pure, Except.pure, Except.bind, bind, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp [Emit.freshTmp, List.append_assoc])

theorem emitSCarry_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e e' : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {bits aTmp bTmp outId a b : Nat}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hsc : e.emitSCarry bits aTmp bTmp = .ok (outId, e'))
    (hpref : e'.types <+: types)
    (ha : Vex.lookupTemp env aTmp = .ok (bits, a))
    (hb : Vex.lookupTemp env bTmp = .ok (bits, b))
    (ha_lt : a < Vex.bitMod bits) (hb_lt : b < Vex.bitMod bits) :
    ∃ env', EmitRun mode l types e' g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' outId = .ok (8, if (BitVec.ofNat bits a).saddOverflow (BitVec.ofNat bits b) then 1 else 0) := by
  unfold Emit.emitSCarry at hsc
  cases hop : opForWidth "Iop_Add" bits with
  | error err => simp [hop, Except.bind, bind] at hsc
  | ok addOp =>
    rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [opForWidth, pure, Except.pure, Except.bind, bind, Except.ok.injEq, Prod.mk.injEq] at hsc
      rcases hsc with ⟨rfl, rfl⟩
      let s1 := e.freshTmp 8 (.op "Iop_Add8" [.tmp aTmp, .tmp bTmp])
      let s2 := s1.2.freshTmp 8 (.op "Iop_Xor8" [.tmp aTmp, .tmp s1.1])
      let s3 := s2.2.freshTmp 8 (.op "Iop_Xor8" [.tmp bTmp, .tmp s1.1])
      let s4 := s3.2.freshTmp 8 (.op "Iop_And8" [.tmp s2.1, .tmp s3.1])
      let s5 := s4.2.freshTmp 8 (.op "Iop_Shr8" [.tmp s4.1, .const 8 7])
      have hp5 : s5.2.types <+: types := hpref
      have hp4 := prefix_of_prefix_append (by simpa [s5, Emit.freshTmp] using hp5)
      have hp3 := prefix_of_prefix_append (by simpa [s4, Emit.freshTmp] using hp4)
      have hp2 := prefix_of_prefix_append (by simpa [s3, Emit.freshTmp] using hp3)
      have hp1 := prefix_of_prefix_append (by simpa [s2, Emit.freshTmp] using hp2)
      let sm := (a + b) % 256
      have hsm : sm < 256 := Nat.mod_lt _ (by decide)
      obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl hsm (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_add8 a b))
      have hx1 : (a ^^^ sm) < 256 := Nat.xor_lt_two_pow ha_lt hsm
      have hx2 : (b ^^^ sm) < 256 := Nat.xor_lt_two_pow hb_lt hsm
      obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl hx1 (evalExpr_op2 (evalExpr_tmp (he1.preserve hr ha)) (evalExpr_tmp h1) (evalOp_xor8 _ _))
      obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp3 rfl hx2 (evalExpr_op2 (evalExpr_tmp (he2.preserve hr1 (he1.preserve hr hb))) (evalExpr_tmp (he2.preserve hr1 h1)) (evalOp_xor8 _ _))
      have hov : ((a ^^^ sm) &&& (b ^^^ sm)) < 256 := show ((a ^^^ sm) &&& (b ^^^ sm)) < 2 ^ 8 from Nat.and_lt_two_pow _ hx2
      obtain ⟨ev4, hr4, he4, h4⟩ := freshTmp_step hr3 hp4 rfl hov (evalExpr_op2 (evalExpr_tmp (he3.preserve hr2 h2)) (evalExpr_tmp h3) (evalOp_and8 _ _))
      have hdiv : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 7 < 2 := by omega
      obtain ⟨ev5, hr5, he5, h5⟩ := freshTmp_step hr4 hp5 rfl (by unfold Vex.bitMod; omega)
        (evalExpr_op2 (evalExpr_tmp h4) (evalExpr_const rfl (by decide)) (evalOp_shr8 _ 7 (by decide)))
      have hiff := scarry_iff 8 a b (by decide) ha_lt hb_lt
      have heq_ov : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 7 = if (BitVec.ofNat 8 a).saddOverflow (BitVec.ofNat 8 b) then 1 else 0 := by
        have hm2 : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 7 % 2 = ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 7 := Nat.mod_eq_of_lt hdiv
        rw [← hm2]
        by_cases h : (BitVec.ofNat 8 a).saddOverflow (BitVec.ofNat 8 b) = true
        · simp [h]; exact hiff.mpr h
        · have hne : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 7 % 2 ≠ 1 := fun h1 => h (hiff.mp h1)
          simp [h]; omega
      rw [heq_ov] at h5
      exact ⟨ev5, hr5, envExtends_trans (by simp [Emit.freshTmp]) he1
        (envExtends_trans (by simp [Emit.freshTmp]) he2
          (envExtends_trans (by simp [Emit.freshTmp]) he3
            (envExtends_trans (by simp [Emit.freshTmp]) he4 he5))), h5⟩
    · simp only [opForWidth, pure, Except.pure, Except.bind, bind, Except.ok.injEq] at hsc
      rcases hsc with ⟨rfl, rfl⟩
      let s1 := e.freshTmp 32 (.op "Iop_Add32" [.tmp aTmp, .tmp bTmp])
      let s2 := s1.2.freshTmp 32 (.op "Iop_Xor32" [.tmp aTmp, .tmp s1.1])
      let s3 := s2.2.freshTmp 32 (.op "Iop_Xor32" [.tmp bTmp, .tmp s1.1])
      let s4 := s3.2.freshTmp 32 (.op "Iop_And32" [.tmp s2.1, .tmp s3.1])
      let s5 := s4.2.freshTmp 32 (.op "Iop_Shr32" [.tmp s4.1, .const 8 31])
      let s6 := s5.2.freshTmp 8 (.op "Iop_32to8" [.tmp s5.1])
      have hp6 : s6.2.types <+: types := hpref
      have hp5 := prefix_of_prefix_append (by simpa [s6, Emit.freshTmp] using hp6)
      have hp4 := prefix_of_prefix_append (by simpa [s5, Emit.freshTmp] using hp5)
      have hp3 := prefix_of_prefix_append (by simpa [s4, Emit.freshTmp] using hp4)
      have hp2 := prefix_of_prefix_append (by simpa [s3, Emit.freshTmp] using hp3)
      have hp1 := prefix_of_prefix_append (by simpa [s2, Emit.freshTmp] using hp2)
      let sm := (a + b) % Vex.bitMod 32
      have hsm : sm < Vex.bitMod 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
      obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl hsm (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_add32 a b))
      have hx1 : (a ^^^ sm) < Vex.bitMod 32 := Nat.xor_lt_two_pow ha_lt hsm
      have hx2 : (b ^^^ sm) < Vex.bitMod 32 := Nat.xor_lt_two_pow hb_lt hsm
      obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl hx1 (evalExpr_op2 (evalExpr_tmp (he1.preserve hr ha)) (evalExpr_tmp h1) (evalOp_xor32 _ _))
      obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp3 rfl hx2 (evalExpr_op2 (evalExpr_tmp (he2.preserve hr1 (he1.preserve hr hb))) (evalExpr_tmp (he2.preserve hr1 h1)) (evalOp_xor32 _ _))
      have hov : ((a ^^^ sm) &&& (b ^^^ sm)) < Vex.bitMod 32 := Nat.and_lt_two_pow _ hx2
      obtain ⟨ev4, hr4, he4, h4⟩ := freshTmp_step hr3 hp4 rfl hov (evalExpr_op2 (evalExpr_tmp (he3.preserve hr2 h2)) (evalExpr_tmp h3) (evalOp_and32 _ _))
      have hdiv : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 31 < 2 := by unfold Vex.bitMod at hov; omega
      obtain ⟨ev5, hr5, he5, h5⟩ := freshTmp_step hr4 hp5 rfl (by unfold Vex.bitMod; omega)
        (evalExpr_op2 (evalExpr_tmp h4) (evalExpr_const rfl (by decide)) (evalOp_shr32 _ 31 (by decide)))
      obtain ⟨ev6, hr6, he6, h6⟩ := freshTmp_step hr5 hp6 rfl (Nat.mod_lt _ (by decide))
        (evalExpr_op1 (evalExpr_tmp h5) (evalOp_32to8 _))
      have hiff := scarry_iff 32 a b (by decide) ha_lt hb_lt
      have heq_ov : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 31 % 256 = if (BitVec.ofNat 32 a).saddOverflow (BitVec.ofNat 32 b) then 1 else 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        have hm2 : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 31 % 2 = ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 31 := Nat.mod_eq_of_lt hdiv
        rw [← hm2]
        by_cases h : (BitVec.ofNat 32 a).saddOverflow (BitVec.ofNat 32 b) = true
        · simp [h]; exact hiff.mpr h
        · have hne : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 31 % 2 ≠ 1 := fun h1 => h (hiff.mp h1)
          simp [h]; omega
      change Vex.lookupTemp ev6 s6.1 = .ok (8, ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 31 % 256) at h6
      rw [heq_ov] at h6
      exact ⟨ev6, hr6, envExtends_trans (by simp [Emit.freshTmp]) he1
        (envExtends_trans (by simp [Emit.freshTmp]) he2
          (envExtends_trans (by simp [Emit.freshTmp]) he3
            (envExtends_trans (by simp [Emit.freshTmp]) he4
              (envExtends_trans (by simp [Emit.freshTmp]) he5 he6)))), h6⟩
    · simp only [opForWidth, pure, Except.pure, Except.bind, bind, Except.ok.injEq] at hsc
      rcases hsc with ⟨rfl, rfl⟩
      let s1 := e.freshTmp 64 (.op "Iop_Add64" [.tmp aTmp, .tmp bTmp])
      let s2 := s1.2.freshTmp 64 (.op "Iop_Xor64" [.tmp aTmp, .tmp s1.1])
      let s3 := s2.2.freshTmp 64 (.op "Iop_Xor64" [.tmp bTmp, .tmp s1.1])
      let s4 := s3.2.freshTmp 64 (.op "Iop_And64" [.tmp s2.1, .tmp s3.1])
      let s5 := s4.2.freshTmp 64 (.op "Iop_Shr64" [.tmp s4.1, .const 8 63])
      let s6 := s5.2.freshTmp 8 (.op "Iop_64to8" [.tmp s5.1])
      have hp6 : s6.2.types <+: types := hpref
      have hp5 := prefix_of_prefix_append (by simpa [s6, Emit.freshTmp] using hp6)
      have hp4 := prefix_of_prefix_append (by simpa [s5, Emit.freshTmp] using hp5)
      have hp3 := prefix_of_prefix_append (by simpa [s4, Emit.freshTmp] using hp4)
      have hp2 := prefix_of_prefix_append (by simpa [s3, Emit.freshTmp] using hp3)
      have hp1 := prefix_of_prefix_append (by simpa [s2, Emit.freshTmp] using hp2)
      let sm := (a + b) % Vex.bitMod 64
      have hsm : sm < Vex.bitMod 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
      obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl hsm (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_add64 a b))
      have hx1 : (a ^^^ sm) < Vex.bitMod 64 := Nat.xor_lt_two_pow ha_lt hsm
      have hx2 : (b ^^^ sm) < Vex.bitMod 64 := Nat.xor_lt_two_pow hb_lt hsm
      obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl hx1 (evalExpr_op2 (evalExpr_tmp (he1.preserve hr ha)) (evalExpr_tmp h1) (evalOp_xor64 _ _))
      obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp3 rfl hx2 (evalExpr_op2 (evalExpr_tmp (he2.preserve hr1 (he1.preserve hr hb))) (evalExpr_tmp (he2.preserve hr1 h1)) (evalOp_xor64 _ _))
      have hov : ((a ^^^ sm) &&& (b ^^^ sm)) < Vex.bitMod 64 := Nat.and_lt_two_pow _ hx2
      obtain ⟨ev4, hr4, he4, h4⟩ := freshTmp_step hr3 hp4 rfl hov (evalExpr_op2 (evalExpr_tmp (he3.preserve hr2 h2)) (evalExpr_tmp h3) (evalOp_and64 _ _))
      have hdiv : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 63 < 2 := by unfold Vex.bitMod at hov; omega
      obtain ⟨ev5, hr5, he5, h5⟩ := freshTmp_step hr4 hp5 rfl (by unfold Vex.bitMod; omega)
        (evalExpr_op2 (evalExpr_tmp h4) (evalExpr_const rfl (by decide)) (evalOp_shr64 _ 63 (by decide)))
      obtain ⟨ev6, hr6, he6, h6⟩ := freshTmp_step hr5 hp6 rfl (Nat.mod_lt _ (by decide))
        (evalExpr_op1 (evalExpr_tmp h5) (evalOp_64to8 _))
      have hiff := scarry_iff 64 a b (by decide) ha_lt hb_lt
      have heq_ov : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 63 % 256 = if (BitVec.ofNat 64 a).saddOverflow (BitVec.ofNat 64 b) then 1 else 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        have hm2 : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 63 % 2 = ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 63 := Nat.mod_eq_of_lt hdiv
        rw [← hm2]
        by_cases h : (BitVec.ofNat 64 a).saddOverflow (BitVec.ofNat 64 b) = true
        · simp [h]; exact hiff.mpr h
        · have hne : ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 63 % 2 ≠ 1 := fun h1 => h (hiff.mp h1)
          simp [h]; omega
      change Vex.lookupTemp ev6 s6.1 = .ok (8, ((a ^^^ sm) &&& (b ^^^ sm)) / 2 ^ 63 % 256) at h6
      rw [heq_ov] at h6
      exact ⟨ev6, hr6, envExtends_trans (by simp [Emit.freshTmp]) he1
        (envExtends_trans (by simp [Emit.freshTmp]) he2
          (envExtends_trans (by simp [Emit.freshTmp]) he3
            (envExtends_trans (by simp [Emit.freshTmp]) he4
              (envExtends_trans (by simp [Emit.freshTmp]) he5 he6)))), h6⟩

theorem emitSBorrow_prefix {e e' : Emit} {bits aTmp bTmp outId : Nat}
    (h : e.emitSBorrow bits aTmp bTmp = .ok (outId, e')) : e.types <+: e'.types := by
  unfold Emit.emitSBorrow at h
  cases hop : opForWidth "Iop_Sub" bits with
  | error err => simp [hop, Except.bind, bind] at h
  | ok subOp =>
    rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      simp only [opForWidth, pure, Except.pure, Except.bind, bind, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp [Emit.freshTmp, List.append_assoc])

theorem emitSBorrow_sim {mode : Vex.Mode} {l : Layout} {types : List Nat}
    {e e' : Emit} {g0 g : Vex.Guest} {env : Vex.TempEnv} {s0 s : State}
    {bits aTmp bTmp outId a b : Nat}
    (hr : EmitRun mode l types e g0 g env s0 s)
    (hsb : e.emitSBorrow bits aTmp bTmp = .ok (outId, e'))
    (hpref : e'.types <+: types)
    (ha : Vex.lookupTemp env aTmp = .ok (bits, a))
    (hb : Vex.lookupTemp env bTmp = .ok (bits, b))
    (ha_lt : a < Vex.bitMod bits) (hb_lt : b < Vex.bitMod bits) :
    ∃ env', EmitRun mode l types e' g0 g env' s0 s ∧
      EnvExtends e env env' ∧
      Vex.lookupTemp env' outId = .ok (8, if (BitVec.ofNat bits a).ssubOverflow (BitVec.ofNat bits b) then 1 else 0) := by
  unfold Emit.emitSBorrow at hsb
  cases hop : opForWidth "Iop_Sub" bits with
  | error err => simp [hop, Except.bind, bind] at hsb
  | ok subOp =>
    rcases opForWidth_ok hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [opForWidth, pure, Except.pure, Except.bind, bind, Except.ok.injEq, Prod.mk.injEq] at hsb
      rcases hsb with ⟨rfl, rfl⟩
      let s1 := e.freshTmp 8 (.op "Iop_Sub8" [.tmp aTmp, .tmp bTmp])
      let s2 := s1.2.freshTmp 8 (.op "Iop_Xor8" [.tmp aTmp, .tmp bTmp])
      let s3 := s2.2.freshTmp 8 (.op "Iop_Xor8" [.tmp aTmp, .tmp s1.1])
      let s4 := s3.2.freshTmp 8 (.op "Iop_And8" [.tmp s2.1, .tmp s3.1])
      let s5 := s4.2.freshTmp 8 (.op "Iop_Shr8" [.tmp s4.1, .const 8 7])
      have hp5 : s5.2.types <+: types := hpref
      have hp4 := prefix_of_prefix_append (by simpa [s5, Emit.freshTmp] using hp5)
      have hp3 := prefix_of_prefix_append (by simpa [s4, Emit.freshTmp] using hp4)
      have hp2 := prefix_of_prefix_append (by simpa [s3, Emit.freshTmp] using hp3)
      have hp1 := prefix_of_prefix_append (by simpa [s2, Emit.freshTmp] using hp2)
      let df := (a + 256 - b) % 256
      have hdf : df < 256 := Nat.mod_lt _ (by decide)
      obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl hdf (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_sub8 a b))
      have hx1 : (a ^^^ b) < 256 := Nat.xor_lt_two_pow ha_lt hb_lt
      have hx2 : (a ^^^ df) < 256 := Nat.xor_lt_two_pow ha_lt hdf
      obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl hx1 (evalExpr_op2 (evalExpr_tmp (he1.preserve hr ha)) (evalExpr_tmp (he1.preserve hr hb)) (evalOp_xor8 _ _))
      obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp3 rfl hx2 (evalExpr_op2 (evalExpr_tmp (he2.preserve hr1 (he1.preserve hr ha))) (evalExpr_tmp (he2.preserve hr1 h1)) (evalOp_xor8 _ _))
      have hov : ((a ^^^ b) &&& (a ^^^ df)) < 256 := show ((a ^^^ b) &&& (a ^^^ df)) < 2 ^ 8 from Nat.and_lt_two_pow _ hx2
      obtain ⟨ev4, hr4, he4, h4⟩ := freshTmp_step hr3 hp4 rfl hov (evalExpr_op2 (evalExpr_tmp (he3.preserve hr2 h2)) (evalExpr_tmp h3) (evalOp_and8 _ _))
      have hdiv : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 7 < 2 := by omega
      obtain ⟨ev5, hr5, he5, h5⟩ := freshTmp_step hr4 hp5 rfl (by unfold Vex.bitMod; omega)
        (evalExpr_op2 (evalExpr_tmp h4) (evalExpr_const rfl (by decide)) (evalOp_shr8 _ 7 (by decide)))
      have hiff := sborrow_iff 8 a b (by decide) ha_lt hb_lt
      have heq_ov : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 7 = if (BitVec.ofNat 8 a).ssubOverflow (BitVec.ofNat 8 b) then 1 else 0 := by
        have hm2 : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 7 % 2 = ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 7 := Nat.mod_eq_of_lt hdiv
        rw [← hm2]
        by_cases h : (BitVec.ofNat 8 a).ssubOverflow (BitVec.ofNat 8 b) = true
        · simp [h]; exact hiff.mpr h
        · have hne : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 7 % 2 ≠ 1 := fun h1 => h (hiff.mp h1)
          simp [h]; omega
      rw [heq_ov] at h5
      exact ⟨ev5, hr5, envExtends_trans (by simp [Emit.freshTmp]) he1
        (envExtends_trans (by simp [Emit.freshTmp]) he2
          (envExtends_trans (by simp [Emit.freshTmp]) he3
            (envExtends_trans (by simp [Emit.freshTmp]) he4 he5))), h5⟩
    · simp only [opForWidth, pure, Except.pure, Except.bind, bind, Except.ok.injEq] at hsb
      rcases hsb with ⟨rfl, rfl⟩
      let s1 := e.freshTmp 32 (.op "Iop_Sub32" [.tmp aTmp, .tmp bTmp])
      let s2 := s1.2.freshTmp 32 (.op "Iop_Xor32" [.tmp aTmp, .tmp bTmp])
      let s3 := s2.2.freshTmp 32 (.op "Iop_Xor32" [.tmp aTmp, .tmp s1.1])
      let s4 := s3.2.freshTmp 32 (.op "Iop_And32" [.tmp s2.1, .tmp s3.1])
      let s5 := s4.2.freshTmp 32 (.op "Iop_Shr32" [.tmp s4.1, .const 8 31])
      let s6 := s5.2.freshTmp 8 (.op "Iop_32to8" [.tmp s5.1])
      have hp6 : s6.2.types <+: types := hpref
      have hp5 := prefix_of_prefix_append (by simpa [s6, Emit.freshTmp] using hp6)
      have hp4 := prefix_of_prefix_append (by simpa [s5, Emit.freshTmp] using hp5)
      have hp3 := prefix_of_prefix_append (by simpa [s4, Emit.freshTmp] using hp4)
      have hp2 := prefix_of_prefix_append (by simpa [s3, Emit.freshTmp] using hp3)
      have hp1 := prefix_of_prefix_append (by simpa [s2, Emit.freshTmp] using hp2)
      let df := (a + Vex.bitMod 32 - b) % Vex.bitMod 32
      have hdf : df < Vex.bitMod 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
      obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl hdf (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_sub32 a b))
      have hx1 : (a ^^^ b) < Vex.bitMod 32 := Nat.xor_lt_two_pow ha_lt hb_lt
      have hx2 : (a ^^^ df) < Vex.bitMod 32 := Nat.xor_lt_two_pow ha_lt hdf
      obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl hx1 (evalExpr_op2 (evalExpr_tmp (he1.preserve hr ha)) (evalExpr_tmp (he1.preserve hr hb)) (evalOp_xor32 _ _))
      obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp3 rfl hx2 (evalExpr_op2 (evalExpr_tmp (he2.preserve hr1 (he1.preserve hr ha))) (evalExpr_tmp (he2.preserve hr1 h1)) (evalOp_xor32 _ _))
      have hov : ((a ^^^ b) &&& (a ^^^ df)) < Vex.bitMod 32 := Nat.and_lt_two_pow _ hx2
      obtain ⟨ev4, hr4, he4, h4⟩ := freshTmp_step hr3 hp4 rfl hov (evalExpr_op2 (evalExpr_tmp (he3.preserve hr2 h2)) (evalExpr_tmp h3) (evalOp_and32 _ _))
      have hdiv : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 31 < 2 := by unfold Vex.bitMod at hov; omega
      obtain ⟨ev5, hr5, he5, h5⟩ := freshTmp_step hr4 hp5 rfl (by unfold Vex.bitMod; omega)
        (evalExpr_op2 (evalExpr_tmp h4) (evalExpr_const rfl (by decide)) (evalOp_shr32 _ 31 (by decide)))
      obtain ⟨ev6, hr6, he6, h6⟩ := freshTmp_step hr5 hp6 rfl (Nat.mod_lt _ (by decide))
        (evalExpr_op1 (evalExpr_tmp h5) (evalOp_32to8 _))
      have hiff := sborrow_iff 32 a b (by decide) ha_lt hb_lt
      have heq_ov : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 31 % 256 = if (BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b) then 1 else 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        have hm2 : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 31 % 2 = ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 31 := Nat.mod_eq_of_lt hdiv
        rw [← hm2]
        by_cases h : (BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b) = true
        · simp [h]; exact hiff.mpr h
        · have hne : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 31 % 2 ≠ 1 := fun h1 => h (hiff.mp h1)
          simp [h]; omega
      change Vex.lookupTemp ev6 s6.1 = .ok (8, ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 31 % 256) at h6
      rw [heq_ov] at h6
      exact ⟨ev6, hr6, envExtends_trans (by simp [Emit.freshTmp]) he1
        (envExtends_trans (by simp [Emit.freshTmp]) he2
          (envExtends_trans (by simp [Emit.freshTmp]) he3
            (envExtends_trans (by simp [Emit.freshTmp]) he4
              (envExtends_trans (by simp [Emit.freshTmp]) he5 he6)))), h6⟩
    · simp only [opForWidth, pure, Except.pure, Except.bind, bind, Except.ok.injEq] at hsb
      rcases hsb with ⟨rfl, rfl⟩
      let s1 := e.freshTmp 64 (.op "Iop_Sub64" [.tmp aTmp, .tmp bTmp])
      let s2 := s1.2.freshTmp 64 (.op "Iop_Xor64" [.tmp aTmp, .tmp bTmp])
      let s3 := s2.2.freshTmp 64 (.op "Iop_Xor64" [.tmp aTmp, .tmp s1.1])
      let s4 := s3.2.freshTmp 64 (.op "Iop_And64" [.tmp s2.1, .tmp s3.1])
      let s5 := s4.2.freshTmp 64 (.op "Iop_Shr64" [.tmp s4.1, .const 8 63])
      let s6 := s5.2.freshTmp 8 (.op "Iop_64to8" [.tmp s5.1])
      have hp6 : s6.2.types <+: types := hpref
      have hp5 := prefix_of_prefix_append (by simpa [s6, Emit.freshTmp] using hp6)
      have hp4 := prefix_of_prefix_append (by simpa [s5, Emit.freshTmp] using hp5)
      have hp3 := prefix_of_prefix_append (by simpa [s4, Emit.freshTmp] using hp4)
      have hp2 := prefix_of_prefix_append (by simpa [s3, Emit.freshTmp] using hp3)
      have hp1 := prefix_of_prefix_append (by simpa [s2, Emit.freshTmp] using hp2)
      let df := (a + Vex.bitMod 64 - b) % Vex.bitMod 64
      have hdf : df < Vex.bitMod 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
      obtain ⟨ev1, hr1, he1, h1⟩ := freshTmp_step hr hp1 rfl hdf (evalExpr_op2 (evalExpr_tmp ha) (evalExpr_tmp hb) (evalOp_sub64 a b))
      have hx1 : (a ^^^ b) < Vex.bitMod 64 := Nat.xor_lt_two_pow ha_lt hb_lt
      have hx2 : (a ^^^ df) < Vex.bitMod 64 := Nat.xor_lt_two_pow ha_lt hdf
      obtain ⟨ev2, hr2, he2, h2⟩ := freshTmp_step hr1 hp2 rfl hx1 (evalExpr_op2 (evalExpr_tmp (he1.preserve hr ha)) (evalExpr_tmp (he1.preserve hr hb)) (evalOp_xor64 _ _))
      obtain ⟨ev3, hr3, he3, h3⟩ := freshTmp_step hr2 hp3 rfl hx2 (evalExpr_op2 (evalExpr_tmp (he2.preserve hr1 (he1.preserve hr ha))) (evalExpr_tmp (he2.preserve hr1 h1)) (evalOp_xor64 _ _))
      have hov : ((a ^^^ b) &&& (a ^^^ df)) < Vex.bitMod 64 := Nat.and_lt_two_pow _ hx2
      obtain ⟨ev4, hr4, he4, h4⟩ := freshTmp_step hr3 hp4 rfl hov (evalExpr_op2 (evalExpr_tmp (he3.preserve hr2 h2)) (evalExpr_tmp h3) (evalOp_and64 _ _))
      have hdiv : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 63 < 2 := by unfold Vex.bitMod at hov; omega
      obtain ⟨ev5, hr5, he5, h5⟩ := freshTmp_step hr4 hp5 rfl (by unfold Vex.bitMod; omega)
        (evalExpr_op2 (evalExpr_tmp h4) (evalExpr_const rfl (by decide)) (evalOp_shr64 _ 63 (by decide)))
      obtain ⟨ev6, hr6, he6, h6⟩ := freshTmp_step hr5 hp6 rfl (Nat.mod_lt _ (by decide))
        (evalExpr_op1 (evalExpr_tmp h5) (evalOp_64to8 _))
      have hiff := sborrow_iff 64 a b (by decide) ha_lt hb_lt
      have heq_ov : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 63 % 256 = if (BitVec.ofNat 64 a).ssubOverflow (BitVec.ofNat 64 b) then 1 else 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        have hm2 : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 63 % 2 = ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 63 := Nat.mod_eq_of_lt hdiv
        rw [← hm2]
        by_cases h : (BitVec.ofNat 64 a).ssubOverflow (BitVec.ofNat 64 b) = true
        · simp [h]; exact hiff.mpr h
        · have hne : ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 63 % 2 ≠ 1 := fun h1 => h (hiff.mp h1)
          simp [h]; omega
      change Vex.lookupTemp ev6 s6.1 = .ok (8, ((a ^^^ b) &&& (a ^^^ df)) / 2 ^ 63 % 256) at h6
      rw [heq_ov] at h6
      exact ⟨ev6, hr6, envExtends_trans (by simp [Emit.freshTmp]) he1
        (envExtends_trans (by simp [Emit.freshTmp]) he2
          (envExtends_trans (by simp [Emit.freshTmp]) he3
            (envExtends_trans (by simp [Emit.freshTmp]) he4
              (envExtends_trans (by simp [Emit.freshTmp]) he5 he6)))), h6⟩

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
