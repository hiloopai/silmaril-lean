module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraLength
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.GhidraToVexLength
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexLength

/-! # General semantic preservation for `vexToGhidraLength` and both length round-trips

Proves `lowerExprL_sim`, `lowerStmtsL_sim`, `vexBlockToGhidraLength_sim`, and
`vexToGhidraLength_execute_sim` for *arbitrary* VEX blocks accepted by `vexToGhidraLength`,
and composes with `ghidraLengthToVex` to prove both `V → G → V` and `G → V → G` round-trips
on the concrete SQLite `sqlite3VarintLen` fixtures over all `UInt64`. -/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Codec (Layout State)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.VexToGhidra

/-! ## Helper lemmas for `isCCRegMarker`, `isConstVal`, `invalidateCCMarkers`, `checkDistinctNat` -/

theorem isConstVal_some {expr : Vex.Raw.Expr} {w v : Nat}
    (h : isConstVal expr w = some v) :
    expr = .const w v ∧ v < Vex.bitMod w := by
  unfold isConstVal at h
  cases expr with
  | const ew ev =>
    dsimp only at h
    by_cases hc : (ew == w && decide (ev < Vex.bitMod ew)) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨rfl, hlt⟩
      exact ⟨rfl, hlt⟩
    · simp [hc] at h
  | _ => cases h

theorem isCCRegMarker_eval {e : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Scratch}
    {s0 : State} {off : Nat} {mk : TmpBinding} {expr : Vex.Raw.Expr}
    (hrel : VexEmitLRel e g env sc)
    (hm : isCCRegMarker e off mk expr = true)
    (hmk : (off = Vex.offCCOp ∧ mk = .ccOpReg) ∨
           (off = Vex.offCCDep1 ∧ mk = .ccDep1Reg) ∨
           (off = Vex.offCCDep2 ∧ mk = .ccDep2Reg) ∨
           (off = Vex.offCCNdep ∧ mk = .ccNdepReg)) :
    ∀ {w' v : Nat} {s' : State},
      Vex.evalExpr .regOnly {} g env s0 expr = .ok (w', v, s') →
      w' = 64 ∧ s' = s0 ∧
      (off = Vex.offCCOp → v = g.ccOp) ∧
      (off = Vex.offCCDep1 → v = g.ccDep1) ∧
      (off = Vex.offCCDep2 → v = g.ccDep2) := by
  intro w' v s' hev
  unfold isCCRegMarker at hm
  cases expr with
  | get goff gw =>
    by_cases h64 : gw = 64
    · subst h64
      have hoff : goff = off := by simpa using hm
      subst hoff
      simp only [Vex.evalExpr, Except.bind, bind, pure, Except.pure] at hev
      cases hrd : g.read goff 64 with
      | error _ => simp [hrd] at hev
      | ok rv =>
        simp only [hrd, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp [Vex.Guest.read, Vex.offCCOp, Vex.offCCDep1, Vex.offCCDep2, Vex.offRIP, Vex.offRAX, Vex.offRCX, Vex.offRDX, Vex.offRSP, Vex.offRSI, Vex.offRDI, Vex.offR8, Vex.offR9] at hrd; exact hrd.symm)
    · exfalso
      split at hm
      · rename_i heq; cases heq; exact h64 rfl
      · rename_i heq; cases heq
      · cases hm
  | tmp id =>
    cases hf : e.tmps.find? (·.1 == id) with
    | none => simp [hf] at hm
    | some p =>
      rcases p with ⟨k, tb⟩
      simp only [hf, beq_iff_eq] at hm
      subst hm
      have ht := hrel.tmpsRel id
      rw [hf] at ht
      simp only [Vex.evalExpr, Except.bind, bind, pure, Except.pure] at hev
      cases hlu : Vex.lookupTemp env id with
      | error _ => simp [hlu] at hev
      | ok p2 =>
        rcases p2 with ⟨tw, tv⟩
        simp only [hlu, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        rcases hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ht.2] at hlu; cases hlu
          exact ⟨rfl, rfl, fun _ => rfl, fun h => by simp [Vex.offCCOp, Vex.offCCDep1] at h,
            fun h => by simp [Vex.offCCOp, Vex.offCCDep2] at h⟩
        · rw [ht.2] at hlu; cases hlu
          exact ⟨rfl, rfl, fun h => by simp [Vex.offCCDep1, Vex.offCCOp] at h, fun _ => rfl,
            fun h => by simp [Vex.offCCDep1, Vex.offCCDep2] at h⟩
        · rw [ht.2] at hlu; cases hlu
          exact ⟨rfl, rfl, fun h => by simp [Vex.offCCDep2, Vex.offCCOp] at h,
            fun h => by simp [Vex.offCCDep2, Vex.offCCDep1] at h, fun _ => rfl⟩
        · obtain ⟨_, hlu'⟩ := ht; rw [hlu'] at hlu; cases hlu
          exact ⟨rfl, rfl, fun h => by simp [Vex.offCCNdep, Vex.offCCOp] at h,
            fun h => by simp [Vex.offCCNdep, Vex.offCCDep1] at h,
            fun h => by simp [Vex.offCCNdep, Vex.offCCDep2] at h⟩
  | _ => cases hm

theorem invalidateCCMarkers_find? (tmps : List (Nat × TmpBinding)) (id : Nat) :
    (invalidateCCMarkers tmps).find? (·.1 == id) =
      (tmps.find? (·.1 == id)).map fun (k, b) =>
        (k, match b with | .ccOpReg | .ccDep1Reg | .ccDep2Reg => .staleCCReg | other => other) := by
  induction tmps with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, b⟩
    unfold invalidateCCMarkers
    simp only [List.map_cons, List.find?_cons]
    cases b <;> (
      by_cases hk : (k == id) = true
      · simp [hk]
      · simp only [hk]; exact ih)

theorem checkDistinctNat_find? {α : Type} {f : α → Nat} {xs : List α} {a : α}
    (hdist : checkDistinctNat (xs.map f) = .ok ())
    (hmem : a ∈ xs) :
    xs.find? (fun x => f x == f a) = some a := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [List.map_cons, checkDistinctNat] at hdist
    by_cases hcont : (rest.map f).contains (f x) = true
    · simp only [hcont, ↓reduceIte] at hdist; cases hdist
    · simp only [hcont, Bool.false_eq_true, ↓reduceIte] at hdist
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp only [List.find?_cons, beq_self_eq_true]
      · have hne : f x ≠ f a := fun heq =>
          hcont (List.contains_iff_mem.mpr (heq ▸ List.mem_map_of_mem htl))
        simp only [List.find?_cons, beq_false_of_ne hne]
        exact ih hdist htl

/-! ## Postcondition predicate for `lowerExprL_sim` and operator helpers -/

@[expose] def ExprSimPost (e e' : EmitL) (g : Vex.Guest) (env : Vex.TempEnv) (sc : Scratch)
    (s0 s' : State) (w w' v : Nat) (vn : Varnode) : Prop :=
  w' = w ∧ s' = s0 ∧ v < Vex.bitMod w ∧
  ∃ sc' ops bytes,
    bitsToBytes w = .ok bytes ∧
    e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
    runPureOps ops sc = .ok sc' ∧
    ScratchExt e.nextU e'.nextU sc sc' ∧
    vn.size = bytes ∧ VnBound e'.nextU vn ∧
    sc'.read vn = .ok v ∧ VexEmitLRel e' g env sc'

private theorem evalOp_1Uto32 (a : Nat) : Vex.evalOp "Iop_1Uto32" [(1, a)] = .ok (32, a % 2) := rfl
private theorem evalOp_1Uto64 (a : Nat) : Vex.evalOp "Iop_1Uto64" [(1, a)] = .ok (64, a % 2) := rfl
private theorem evalOp_32to1 (a : Nat) : Vex.evalOp "Iop_32to1" [(32, a)] = .ok (1, a % 2) := rfl
private theorem evalOp_not1 (a : Nat) : Vex.evalOp "Iop_Not1" [(1, a)] = .ok (1, if a % 2 == 0 then 1 else 0) := rfl
private theorem evalOp_mul8 (a b : Nat) : Vex.evalOp "Iop_Mul8" [(8, a), (8, b)] = .ok (8, (a * b) % 256) := rfl
private theorem evalOp_mul32 (a b : Nat) : Vex.evalOp "Iop_Mul32" [(32, a), (32, b)] = .ok (32, (a * b) % Vex.bitMod 32) := rfl

private theorem lowerExprL_eval_1arg
    {e e1 : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc sc1 : Scratch} {s0 : State}
    {va : Nat} {vna : Varnode} {bytesA : Nat} {ops1 : List Op}
    (hrel : VexEmitLRel e g env sc)
    (hext1 : ScratchExt e.nextU e1.nextU sc sc1)
    (ht1 : e1.tmps = e.tmps) (hp1 : e1.pending = e.pending)
    (ho1 : e1.ops = e.ops ++ ops1) (hr1 : runPureOps ops1 sc = .ok sc1)
    (hszA : vna.size = bytesA) (hrdA : sc1.read vna = .ok va)
    {outW outBytes outV : Nat} {uop : Unary}
    (hbyOut : outBytes = 1 ∨ outBytes = 4 ∨ outBytes = 8)
    (hbbOut : bitsToBytes outW = .ok outBytes)
    (houtLt : outV < Vex.bitMod outW)
    (hwu : uop.widths outBytes bytesA = true)
    (hevu : uop.eval bytesA va = outV) :
    ExprSimPost e ((e1.freshU outBytes).2.addOp (.unary uop (e1.freshU outBytes).1 vna))
      g env sc s0 s0 outW outW outV (e1.freshU outBytes).1 := by
  dsimp only [ExprSimPost, EmitL.freshU, EmitL.addOp]
  let sc2 : Scratch := { sc1 with temps := (e1.nextU, outBytes, outV) :: sc1.temps }
  have he2 := scratchExt_alloc hext1.mod8 hext1.tempsBound outBytes outV
  have hrun2 : runPureOps [.unary uop (.u e1.nextU outBytes) vna] sc1 = .ok sc2 := by
    rw [runPureOps_unary uop outV hrdA (scratch_write_u hext1.mod8 hbyOut)
      (by rw [hszA]; exact hwu) (by rw [hszA]; exact hevu)]
    rfl
  have hext12 := hext1.trans he2
  exact ⟨rfl, rfl, houtLt, sc2, ops1 ++ [.unary uop (.u e1.nextU outBytes) vna], outBytes,
    hbbOut, by rw [ho1, List.append_assoc], ht1, hp1,
    by rw [runPureOps_append hr1, hrun2], hext12, rfl,
    fun off _ heq => by cases heq; omega,
    scratch_read_u_eq, hrel.extend hext12 ht1 hp1⟩

private theorem lowerExprL_eval_2arg
    {e e1 e2 : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc sc1 sc2 : Scratch} {s0 : State}
    {va vb : Nat} {vna vnb : Varnode} {bytesA bytesB : Nat} {ops1 ops2 : List Op}
    (hrel : VexEmitLRel e g env sc)
    (hext1 : ScratchExt e.nextU e1.nextU sc sc1)
    (hext2 : ScratchExt e1.nextU e2.nextU sc1 sc2)
    (ht1 : e1.tmps = e.tmps) (hp1 : e1.pending = e.pending)
    (ht2 : e2.tmps = e1.tmps) (hp2 : e2.pending = e1.pending)
    (ho1 : e1.ops = e.ops ++ ops1) (ho2 : e2.ops = e1.ops ++ ops2)
    (hr1 : runPureOps ops1 sc = .ok sc1) (hr2 : runPureOps ops2 sc1 = .ok sc2)
    (hszA : vna.size = bytesA) (hszB : vnb.size = bytesB)
    (hbA : VnBound e1.nextU vna)
    (hrdA : sc1.read vna = .ok va) (hrdB : sc2.read vnb = .ok vb)
    {outW outBytes outV : Nat} {bop : Binary}
    (hbyOut : outBytes = 1 ∨ outBytes = 4 ∨ outBytes = 8)
    (hbbOut : bitsToBytes outW = .ok outBytes)
    (houtLt : outV < Vex.bitMod outW)
    (hwb : bop.widths outBytes bytesA bytesB = true)
    (hevb : bop.eval bytesA va vb = outV) :
    ExprSimPost e ((e2.freshU outBytes).2.addOp (.binary bop (e2.freshU outBytes).1 vna vnb))
      g env sc s0 s0 outW outW outV (e2.freshU outBytes).1 := by
  dsimp only [ExprSimPost, EmitL.freshU, EmitL.addOp]
  let sc3 : Scratch := { sc2 with temps := (e2.nextU, outBytes, outV) :: sc2.temps }
  have he3 := scratchExt_alloc hext2.mod8 hext2.tempsBound outBytes outV
  have hrdA2 : sc2.read vna = .ok va := (hext2.readOld vna hbA).trans hrdA
  have hrun3 : runPureOps [.binary bop (.u e2.nextU outBytes) vna vnb] sc2 = .ok sc3 := by
    rw [runPureOps_binary bop outV hrdA2 hrdB (scratch_write_u hext2.mod8 hbyOut)
      (by rw [hszA, hszB]; exact hwb) (by rw [hszA]; exact hevb)]
    rfl
  have hext123 := hext1.trans (hext2.trans he3)
  exact ⟨rfl, rfl, houtLt, sc3, ops1 ++ ops2 ++ [.binary bop (.u e2.nextU outBytes) vna vnb], outBytes,
    hbbOut, by rw [ho2, ho1]; simp [List.append_assoc], ht2.trans ht1, hp2.trans hp1,
    by rw [runPureOps_append (by rw [runPureOps_append hr1, hr2]), hrun3], hext123, rfl,
    fun off _ heq => by cases heq; omega,
    scratch_read_u_eq, hrel.extend hext123 (ht2.trans ht1) (hp2.trans hp1)⟩

private theorem evalOp_1arg_mem {name : String} {wa va wr vr : Nat}
    (hop : Vex.evalOp name [(wa, va)] = .ok (wr, vr)) :
    name = "Iop_1Uto8" ∨ name = "Iop_1Uto32" ∨ name = "Iop_1Uto64" ∨ name = "Iop_Not1" ∨
    name = "Iop_8Uto32" ∨ name = "Iop_8Uto64" ∨ name = "Iop_8Sto32" ∨ name = "Iop_8Sto64" ∨
    name = "Iop_32Uto64" ∨ name = "Iop_32Sto64" ∨ name = "Iop_32to8" ∨ name = "Iop_32to1" ∨
    name = "Iop_64to32" ∨ name = "Iop_64to8" ∨ name = "Iop_64to1" := by
  unfold Vex.evalOp at hop
  split at hop
  · split at hop <;> first | simp | cases hop
  · split at hop <;> first | simp | cases hop
  · split at hop <;> first | simp | cases hop
  · split at hop <;> first | simp | cases hop
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · cases hop

private theorem lowerOpL_1arg_sim
    {name : String} {a : Vex.Raw.Expr}
    {e e' : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Scratch} {s0 s1 : State}
    {w wr wa' va vr : Nat} {vn : Varnode}
    (hrel : VexEmitLRel e g env sc)
    (hlo : lowerOpL e name [a] = .ok (w, vn, e'))
    (hevA : Vex.evalExpr .regOnly {} g env s0 a = .ok (wa', va, s1))
    (hop : Vex.evalOp name [(wa', va)] = .ok (wr, vr))
    (ihA : ∀ {e1 : EmitL} {w1 : Nat} {vn1 : Varnode},
      lowerExprL e a = .ok (w1, vn1, e1) → ExprSimPost e e1 g env sc s0 s1 w1 wa' va vn1) :
    ExprSimPost e e' g env sc s0 s1 w wr vr vn := by
  have hmod2 : ∀ x, x < 2 → x % 2 = x := fun x hx => Nat.mod_eq_of_lt hx
  have hmod256 : ∀ x, x < 256 → x % 256 = x := fun x hx => Nat.mod_eq_of_lt hx
  have hmod32 : ∀ x, x < Vex.bitMod 32 → x % Vex.bitMod 32 = x := fun x hx => Nat.mod_eq_of_lt hx
  have hlowBit : ∀ (nb : Nat) (x : Nat), (if (x &&& 1) = 0 then 0 else 1) = x % 2 := by
    intro _ x; rw [Nat.and_one_is_mod]; have : x % 2 < 2 := Nat.mod_lt x (by decide); split <;> omega
  -- Helper for 1-arg ops after lowering `a`
  have hstep_to1 : ∀ (bA : Nat) (e1 : EmitL) (sc1 : Scratch) (ops1 : List Op) (vna : Varnode),
      (bA = 4 ∨ bA = 8) →
      ScratchExt e.nextU e1.nextU sc sc1 →
      e1.tmps = e.tmps → e1.pending = e.pending →
      e1.ops = e.ops ++ ops1 → runPureOps ops1 sc = .ok sc1 →
      vna.size = bA → sc1.read vna = .ok va →
      let (uBit, eA) := e1.freshU bA
      let (uRes, eB) := eA.freshU 1
      let eC := eB.addOps [.binary .INT_AND uBit vna (.k bA 1), .binary .INT_NOTEQUAL uRes uBit (.k bA 0)]
      ExprSimPost e eC g env sc s0 s0 1 1 (va % 2) uRes := by
    intro bA e1 sc1 ops1 vna hbA hext1 ht1 hp1 ho1 hr1 hszA hrdA
    dsimp only [ExprSimPost, EmitL.freshU, EmitL.addOps]
    have hbyA : bA = 1 ∨ bA = 4 ∨ bA = 8 := by rcases hbA with rfl | rfl <;> omega
    have h1lt : 1 < modulus bA := by rcases hbA with rfl | rfl <;> decide
    have h0lt : 0 < modulus bA := by rcases hbA with rfl | rfl <;> decide
    let sA : Scratch := { sc1 with temps := (e1.nextU, bA, va &&& 1) :: sc1.temps }
    let sB : Scratch := { sA with temps := (e1.nextU + 8, 1, va % 2) :: sA.temps }
    have heA := scratchExt_alloc hext1.mod8 hext1.tempsBound bA (va &&& 1)
    have hmodA : (e1.nextU + 8) % 8 = 0 := by have := hext1.mod8; omega
    have heB := scratchExt_alloc hmodA heA.tempsBound 1 (va % 2)
    have hrunAB : runPureOps [
        .binary .INT_AND (.u e1.nextU bA) vna (.k bA 1),
        .binary .INT_NOTEQUAL (.u (e1.nextU + 8) 1) (.u e1.nextU bA) (.k bA 0)] sc1 = .ok sB := by
      rw [runPureOps_binary .INT_AND (va &&& 1) hrdA (scratch_read_k hbyA h1lt)
        (scratch_write_u hext1.mod8 hbyA) (by rw [hszA]; simp [Binary.widths, Varnode.size]) rfl]
      rw [runPureOps_binary .INT_NOTEQUAL (va % 2) scratch_read_u_eq (scratch_read_k hbyA h0lt)
        (scratch_write_u hmodA (Or.inl rfl)) (by simp [Binary.widths, Varnode.size])
        (by simp only [Binary.eval]; rw [Nat.and_one_is_mod]; have hlt2 : va % 2 < 2 := Nat.mod_lt va (by decide); split <;> omega)]
      rfl
    have hextAll := hext1.trans (heA.trans heB)
    exact ⟨rfl, rfl, Nat.mod_lt va (by decide), sB,
      ops1 ++ [.binary .INT_AND (.u e1.nextU bA) vna (.k bA 1), .binary .INT_NOTEQUAL (.u (e1.nextU + 8) 1) (.u e1.nextU bA) (.k bA 0)],
      1, rfl, by rw [ho1, List.append_assoc], ht1, hp1,
      by rw [runPureOps_append hr1, hrunAB], hextAll, rfl,
      fun off _ heq => by cases heq; omega, scratch_read_u_eq, hrel.extend hextAll ht1 hp1⟩
  by_cases hname : name = "Iop_1Uto8"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 1 do throw (BridgeError.typeMismatch 1 wa)
      return (8, vna, e1) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 1) = true
      · have hwa1 : wa = 1 := by simpa using hwa
        subst hwa1
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, hva, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, hbA, hrdA, hrel1⟩ := ihA ha
        cases hbbA
        rw [evalOp_1Uto8] at hop; cases hop
        rw [hmod2 va hva]
        exact ⟨rfl, rfl, Nat.lt_trans hva (by decide), sc1, ops1, 1, rfl, ho1, ht1, hp1, hr1, hext1, hszA, hbA, hrdA, hrel1⟩
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_1Uto32"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 1 do throw (BridgeError.typeMismatch 1 wa)
      let (u, e2) := e1.freshU 4
      return (32, u, e2.addOp (.unary .INT_ZEXT u vna)) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 1) = true
      · have hwa1 : wa = 1 := by simpa using hwa
        subst hwa1
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, hva, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, _, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_1Uto32] at hop; cases hop
        rw [hmod2 va hva]
        exact lowerExprL_eval_1arg hrel hext1 ht1 hp1 ho1 hr1 hszA hrdA (Or.inr (Or.inl rfl)) rfl (Nat.lt_trans hva (by decide)) (by rfl) rfl
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_1Uto64"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 1 do throw (BridgeError.typeMismatch 1 wa)
      let (u, e2) := e1.freshU 8
      return (64, u, e2.addOp (.unary .INT_ZEXT u vna)) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 1) = true
      · have hwa1 : wa = 1 := by simpa using hwa
        subst hwa1
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, hva, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, _, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_1Uto64] at hop; cases hop
        rw [hmod2 va hva]
        exact lowerExprL_eval_1arg hrel hext1 ht1 hp1 ho1 hr1 hszA hrdA (Or.inr (Or.inr rfl)) rfl (Nat.lt_trans hva (by decide)) (by rfl) rfl
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_8Uto32"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 8 do throw (BridgeError.typeMismatch 8 wa)
      let (u, e2) := e1.freshU 4
      return (32, u, e2.addOp (.unary .INT_ZEXT u vna)) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 8) = true
      · have hwa8 : wa = 8 := by simpa using hwa
        subst hwa8
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, hva, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, _, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_8Uto32] at hop; cases hop
        rw [hmod256 va hva]
        exact lowerExprL_eval_1arg hrel hext1 ht1 hp1 ho1 hr1 hszA hrdA (Or.inr (Or.inl rfl)) rfl (Nat.lt_trans hva (by decide)) (by rfl) rfl
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_8Uto64"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 8 do throw (BridgeError.typeMismatch 8 wa)
      let (u, e2) := e1.freshU 8
      return (64, u, e2.addOp (.unary .INT_ZEXT u vna)) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 8) = true
      · have hwa8 : wa = 8 := by simpa using hwa
        subst hwa8
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, hva, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, _, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_8Uto64] at hop; cases hop
        rw [hmod256 va hva]
        exact lowerExprL_eval_1arg hrel hext1 ht1 hp1 ho1 hr1 hszA hrdA (Or.inr (Or.inr rfl)) rfl (Nat.lt_trans hva (by decide)) (by rfl) rfl
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_32Uto64"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 32 do throw (BridgeError.typeMismatch 32 wa)
      let (u, e2) := e1.freshU 8
      return (64, u, e2.addOp (.unary .INT_ZEXT u vna)) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 32) = true
      · have hwa32 : wa = 32 := by simpa using hwa
        subst hwa32
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, hva, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, _, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_32Uto64] at hop; cases hop
        rw [hmod32 va hva]
        exact lowerExprL_eval_1arg hrel hext1 ht1 hp1 ho1 hr1 hszA hrdA (Or.inr (Or.inr rfl)) rfl (Nat.lt_trans hva (by decide)) (by rfl) rfl
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_64to32"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 64 do throw (BridgeError.typeMismatch 64 wa)
      let (u, e2) := e1.emitTrunc64to32 vna
      return (32, u, e2) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 64) = true
      · have hwa64 : wa = 64 := by simpa using hwa
        subst hwa64
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, _, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, hbA, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_64to32] at hop; cases hop
        obtain ⟨sc2, ops2, ho2, ht2, hp2, hr2, hext2, hsz2, hb2, hrd2⟩ :=
          emitTrunc64to32_sim hext1.mod8 hext1.tempsBound hszA hbA hrdA
        have hext12 := hext1.trans hext2
        exact ⟨rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos 32), sc2, ops1 ++ ops2, 4, rfl,
          by rw [ho2, ho1, List.append_assoc], ht2.trans ht1, hp2.trans hp1,
          by rw [runPureOps_append hr1, hr2], hext12, hsz2, hb2, hrd2,
          hrel.extend hext12 (ht2.trans ht1) (hp2.trans hp1)⟩
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_64to8"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 64 do throw (BridgeError.typeMismatch 64 wa)
      let (u, e2) := e1.emitTrunc64to8 vna
      return (8, u, e2) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 64) = true
      · have hwa64 : wa = 64 := by simpa using hwa
        subst hwa64
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, _, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, hbA, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_64to8] at hop; cases hop
        obtain ⟨sc2, ops2, ho2, ht2, hp2, hr2, hext2, hsz2, hb2, hrd2⟩ :=
          emitTrunc64to8_sim hext1.mod8 hext1.tempsBound hszA hbA hrdA
        have hext12 := hext1.trans hext2
        exact ⟨rfl, rfl, Nat.mod_lt _ (by decide), sc2, ops1 ++ ops2, 1, rfl,
          by rw [ho2, ho1, List.append_assoc], ht2.trans ht1, hp2.trans hp1,
          by rw [runPureOps_append hr1, hr2], hext12, hsz2, hb2, hrd2,
          hrel.extend hext12 (ht2.trans ht1) (hp2.trans hp1)⟩
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_32to8"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 32 do throw (BridgeError.typeMismatch 32 wa)
      let (u64, e2) := e1.freshU 8
      let e2 := e2.addOp (.unary .INT_ZEXT u64 vna)
      let (u8, e3) := e2.emitTrunc64to8 u64
      return (8, u8, e3) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 32) = true
      · have hwa32 : wa = 32 := by simpa using hwa
        subst hwa32
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, hva, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, _, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_32to8] at hop; cases hop
        let e2 := (e1.freshU 8).2.addOp (.unary .INT_ZEXT (e1.freshU 8).1 vna)
        let sc2 : Scratch := { sc1 with temps := (e1.nextU, 8, va) :: sc1.temps }
        have he2 := scratchExt_alloc hext1.mod8 hext1.tempsBound 8 va
        have hrun2 : runPureOps [.unary .INT_ZEXT (.u e1.nextU 8) vna] sc1 = .ok sc2 := by
          rw [runPureOps_unary .INT_ZEXT va hrdA (scratch_write_u hext1.mod8 (Or.inr (Or.inr rfl))) (by rw [hszA]; rfl) rfl]
          rfl
        obtain ⟨sc3, ops3, ho3, ht3, hp3, hr3, hext3, hsz3, hb3, hrd3⟩ :=
          emitTrunc64to8_sim (e := e2) (src := .u e1.nextU 8) he2.mod8 he2.tempsBound rfl
            (fun off _ heq => by cases heq; dsimp [e2, EmitL.freshU, EmitL.addOp]; omega) scratch_read_u_eq
        have hext123 := hext1.trans (he2.trans hext3)
        exact ⟨rfl, rfl, Nat.mod_lt _ (by decide), sc3, ops1 ++ [.unary .INT_ZEXT (.u e1.nextU 8) vna] ++ ops3, 1, rfl,
          by change (e2.emitTrunc64to8 (.u e1.nextU 8)).2.ops = _; rw [ho3]; dsimp [e2, EmitL.freshU, EmitL.addOp]; rw [ho1]; simp [List.append_assoc],
          ht3.trans ht1, hp3.trans hp1,
          by rw [runPureOps_append (by rw [runPureOps_append hr1, hrun2]), hr3],
          hext123, hsz3, hb3, hrd3, hrel.extend hext123 (ht3.trans ht1) (hp3.trans hp1)⟩
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_64to1"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 64 do throw (BridgeError.typeMismatch 64 wa)
      let (uBit, e2) := e1.freshU 8
      let (uRes, e3) := e2.freshU 1
      let e4 := e3.addOps [.binary .INT_AND uBit vna (.k 8 1), .binary .INT_NOTEQUAL uRes uBit (.k 8 0)]
      return (1, uRes, e4) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 64) = true
      · have hwa64 : wa = 64 := by simpa using hwa
        subst hwa64
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, _, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, _, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_64to1] at hop; cases hop
        exact hstep_to1 8 e1 sc1 ops1 vna (Or.inr rfl) hext1 ht1 hp1 ho1 hr1 hszA hrdA
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_32to1"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 32 do throw (BridgeError.typeMismatch 32 wa)
      let (uBit, e2) := e1.freshU 4
      let (uRes, e3) := e2.freshU 1
      let e4 := e3.addOps [.binary .INT_AND uBit vna (.k 4 1), .binary .INT_NOTEQUAL uRes uBit (.k 4 0)]
      return (1, uRes, e4) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 32) = true
      · have hwa32 : wa = 32 := by simpa using hwa
        subst hwa32
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, _, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, _, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_32to1] at hop; cases hop
        exact hstep_to1 4 e1 sc1 ops1 vna (Or.inl rfl) hext1 ht1 hp1 ho1 hr1 hszA hrdA
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_Not1"
  · subst hname
    change (do
      let (wa, vna, e1) ← lowerExprL e a
      unless wa == 1 do throw (BridgeError.typeMismatch 1 wa)
      let (u, e2) := e1.freshU 1
      return (1, u, e2.addOp (.unary .BOOL_NEGATE u vna)) : Except BridgeError _) = .ok (w, vn, e') at hlo
    cases ha : lowerExprL e a with
    | error _ => simp [ha, Except.bind, bind] at hlo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha, Except.bind, bind] at hlo
      by_cases hwa : (wa == 1) = true
      · have hwa1 : wa = 1 := by simpa using hwa
        subst hwa1
        simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, hva, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, _, hrdA, _⟩ := ihA ha
        cases hbbA
        rw [evalOp_not1] at hop; cases hop
        have hnotEq : (if va % 2 == 0 then 1 else 0) = va ^^^ 1 := by
          have : va = 0 ∨ va = 1 := by unfold Vex.bitMod at hva; omega
          rcases this with rfl | rfl <;> decide
        rw [hnotEq]
        have hxlt : va ^^^ 1 < Vex.bitMod 1 := by
          have : va = 0 ∨ va = 1 := by unfold Vex.bitMod at hva; omega
          rcases this with rfl | rfl <;> decide
        exact lowerExprL_eval_1arg hrel hext1 ht1 hp1 ho1 hr1 hszA hrdA (Or.inl rfl) rfl hxlt (by rfl) rfl
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hlo
  by_cases hname : name = "Iop_8Sto32"
  · subst hname
    have hno : lowerOpL e "Iop_8Sto32" [a] = .error (.unsupportedOp "Iop_8Sto32" 1) := rfl
    rw [hno] at hlo; cases hlo
  by_cases hname : name = "Iop_8Sto64"
  · subst hname
    have hno : lowerOpL e "Iop_8Sto64" [a] = .error (.unsupportedOp "Iop_8Sto64" 1) := rfl
    rw [hno] at hlo; cases hlo
  by_cases hname : name = "Iop_32Sto64"
  · subst hname
    have hno : lowerOpL e "Iop_32Sto64" [a] = .error (.unsupportedOp "Iop_32Sto64" 1) := rfl
    rw [hno] at hlo; cases hlo
  have hmem := evalOp_1arg_mem hop
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd rfl ‹_›

private theorem evalOp_2arg_mem {name : String} {wa va wb vb wr vr : Nat}
    (hop : Vex.evalOp name [(wa, va), (wb, vb)] = .ok (wr, vr)) :
    name = "Iop_Add8" ∨ name = "Iop_Add32" ∨ name = "Iop_Add64" ∨
    name = "Iop_Sub8" ∨ name = "Iop_Sub32" ∨ name = "Iop_Sub64" ∨
    name = "Iop_Mul8" ∨ name = "Iop_Mul32" ∨ name = "Iop_Mul64" ∨
    name = "Iop_And8" ∨ name = "Iop_And32" ∨ name = "Iop_And64" ∨
    name = "Iop_Or8" ∨ name = "Iop_Or32" ∨ name = "Iop_Or64" ∨
    name = "Iop_Xor8" ∨ name = "Iop_Xor32" ∨ name = "Iop_Xor64" ∨
    name = "Iop_Shr8" ∨ name = "Iop_Shr32" ∨ name = "Iop_Shr64" ∨
    name = "Iop_Shl8" ∨ name = "Iop_Shl32" ∨ name = "Iop_Shl64" ∨
    name = "Iop_CmpEQ8" ∨ name = "Iop_CmpEQ32" ∨ name = "Iop_CmpEQ64" ∨
    name = "Iop_CmpNE8" ∨ name = "Iop_CmpNE32" ∨ name = "Iop_CmpNE64" ∨
    name = "Iop_CmpLT32U" ∨ name = "Iop_CmpLT64U" ∨ name = "Iop_CmpLE64U" ∨
    name = "Iop_CmpLT32S" ∨ name = "Iop_CmpLT64S" := by
  unfold Vex.evalOp at hop
  split at hop
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · split at hop <;> first | simp | cases hop
  · split at hop <;> first | simp | cases hop
  · split at hop <;> first | simp | cases hop
  · split at hop <;> first | simp | cases hop
  · split at hop <;> first | simp | cases hop
  · cases hop

private theorem lowerOpL_2arg_sim
    {name : String} {a b : Vex.Raw.Expr}
    {e e' : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Scratch} {s0 s1 s2 : State}
    {w wr wa' va wb' vb vr : Nat} {vn : Varnode}
    (hrel : VexEmitLRel e g env sc)
    (hlo : lowerOpL e name [a, b] = .ok (w, vn, e'))
    (hevA : Vex.evalExpr .regOnly {} g env s0 a = .ok (wa', va, s1))
    (hevB : Vex.evalExpr .regOnly {} g env s1 b = .ok (wb', vb, s2))
    (hop : Vex.evalOp name [(wa', va), (wb', vb)] = .ok (wr, vr))
    (ihA : ∀ {e1 : EmitL} {w1 : Nat} {vn1 : Varnode},
      lowerExprL e a = .ok (w1, vn1, e1) → ExprSimPost e e1 g env sc s0 s1 w1 wa' va vn1)
    (ihB : ∀ {e1 e2 : EmitL} {sc1 : Scratch} {w2 : Nat} {vn2 : Varnode},
      VexEmitLRel e1 g env sc1 → lowerExprL e1 b = .ok (w2, vn2, e2) →
      ExprSimPost e1 e2 g env sc1 s1 s2 w2 wb' vb vn2) :
    ExprSimPost e e' g env sc s0 s2 w wr vr vn := by
  -- Helper for 2-arg ops that lower `a` then `b` with `wa = wA ∧ wb = wB`
  have hlowerAB : ∀ {wA wB : Nat} {e1 e2 : EmitL} {vna vnb : Varnode},
      lowerExprL e a = .ok (wA, vna, e1) → lowerExprL e1 b = .ok (wB, vnb, e2) →
      wa' = wA ∧ wb' = wB ∧ s1 = s0 ∧ s2 = s0 ∧ va < Vex.bitMod wA ∧ vb < Vex.bitMod wB ∧
      ∃ sc1 sc2 ops1 ops2 bA bB,
        bitsToBytes wA = .ok bA ∧ bitsToBytes wB = .ok bB ∧
        e1.ops = e.ops ++ ops1 ∧ e2.ops = e1.ops ++ ops2 ∧
        e1.tmps = e.tmps ∧ e2.tmps = e1.tmps ∧
        e1.pending = e.pending ∧ e2.pending = e1.pending ∧
        runPureOps ops1 sc = .ok sc1 ∧ runPureOps ops2 sc1 = .ok sc2 ∧
        ScratchExt e.nextU e1.nextU sc sc1 ∧ ScratchExt e1.nextU e2.nextU sc1 sc2 ∧
        vna.size = bA ∧ vnb.size = bB ∧ VnBound e1.nextU vna ∧ VnBound e2.nextU vnb ∧
        sc1.read vna = .ok va ∧ sc2.read vnb = .ok vb := by
    intro wA wB e1 e2 vna vnb ha hb
    obtain ⟨rfl, rfl, hva, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, hbA, hrdA, hrel1⟩ := ihA ha
    obtain ⟨rfl, rfl, hvb, sc2, ops2, bB, hbbB, ho2, ht2, hp2, hr2, hext2, hszB, hbB, hrdB, _⟩ := ihB hrel1 hb
    exact ⟨rfl, rfl, rfl, rfl, hva, hvb, sc1, sc2, ops1, ops2, bA, bB, hbbA, hbbB, ho1, ho2, ht1, ht2, hp1, hp2,
      hr1, hr2, hext1, hext2, hszA, hszB, hbA, hbB, hrdA, hrdB⟩
  -- Helper for uniform 8/32/64 binary arithmetic/bitwise ops (`Add`, `Sub`, `Mul`, `And`, `Or`)
  have hArith : ∀ (bop : Binary) (w0 bytes0 : Nat),
      (w0 = 8 ∧ bytes0 = 1) ∨ (w0 = 32 ∧ bytes0 = 4) ∨ (w0 = 64 ∧ bytes0 = 8) →
      (do
        let bytes ← bitsToBytes w0
        let (wa, vna, e1) ← lowerExprL e a
        let (wb, vnb, e2) ← lowerExprL e1 b
        unless wa == w0 && wb == w0 do throw (BridgeError.typeMismatch w0 wa)
        let (u, e3) := e2.freshU bytes
        return (w0, u, e3.addOp (.binary bop u vna vnb))) = .ok (w, vn, e') →
      (wa' = w0 → wb' = w0 → va < Vex.bitMod w0 → vb < Vex.bitMod w0 →
        wr = w0 ∧ vr = bop.eval bytes0 va vb ∧ vr < Vex.bitMod w0) →
      bop.widths bytes0 bytes0 bytes0 = true →
      ExprSimPost e e' g env sc s0 s2 w wr vr vn := by
    intro bop w0 bytes0 hw0 hdo hspec hwb
    have hbb0 : bitsToBytes w0 = .ok bytes0 := by rcases hw0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hby0 : bytes0 = 1 ∨ bytes0 = 4 ∨ bytes0 = 8 := by rcases hw0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    simp only [hbb0, Except.bind, bind] at hdo
    cases ha : lowerExprL e a with
    | error _ => simp [ha] at hdo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha] at hdo
      cases hb : lowerExprL e1 b with
      | error _ => simp [hb] at hdo
      | ok rb =>
        rcases rb with ⟨wb, vnb, e2⟩
        simp only [hb] at hdo
        by_cases hww : (wa == w0 && wb == w0) = true
        · simp only [hww, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdo
          rcases hdo with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hww
          rcases hww with ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl, rfl, rfl, hva, hvb, sc1, sc2, ops1, ops2, bA, bB, hbbA, hbbB, ho1, ho2, ht1, ht2, hp1, hp2, hr1, hr2, hext1, hext2, hszA, hszB, hbA, _, hrdA, hrdB⟩ :=
            hlowerAB ha hb
          rw [hbb0] at hbbA hbbB; cases hbbA; cases hbbB
          obtain ⟨rfl, rfl, hvr⟩ := hspec rfl rfl hva hvb
          exact lowerExprL_eval_2arg hrel hext1 hext2 ht1 hp1 ht2 hp2 ho1 ho2 hr1 hr2 hszA hszB hbA hrdA hrdB
            hby0 hbb0 hvr hwb rfl
        · simp [hww, throw, throwThe, MonadExceptOf.throw] at hdo
  -- Helper for CmpEQ / CmpNE / CmpLTS
  have hCmp : ∀ (bop : Binary) (w0 bytes0 : Nat),
      (w0 = 8 ∧ bytes0 = 1) ∨ (w0 = 32 ∧ bytes0 = 4) ∨ (w0 = 64 ∧ bytes0 = 8) →
      (do
        let (wa, vna, e1) ← lowerExprL e a
        let (wb, vnb, e2) ← lowerExprL e1 b
        unless wa == w0 && wb == w0 do throw (BridgeError.typeMismatch w0 wa)
        let (u, e3) := e2.freshU 1
        return (1, u, e3.addOp (.binary bop u vna vnb))) = .ok (w, vn, e') →
      (wa' = w0 → wb' = w0 → va < Vex.bitMod w0 → vb < Vex.bitMod w0 →
        wr = 1 ∧ vr = bop.eval bytes0 va vb ∧ vr < 2) →
      bop.widths 1 bytes0 bytes0 = true →
      ExprSimPost e e' g env sc s0 s2 w wr vr vn := by
    intro bop w0 bytes0 hw0 hdo hspec hwb
    have hbb0 : bitsToBytes w0 = .ok bytes0 := by rcases hw0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    simp only [Except.bind, bind] at hdo
    cases ha : lowerExprL e a with
    | error _ => simp [ha] at hdo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha] at hdo
      cases hb : lowerExprL e1 b with
      | error _ => simp [hb] at hdo
      | ok rb =>
        rcases rb with ⟨wb, vnb, e2⟩
        simp only [hb] at hdo
        by_cases hww : (wa == w0 && wb == w0) = true
        · simp only [hww, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdo
          rcases hdo with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hww
          rcases hww with ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl, rfl, rfl, hva, hvb, sc1, sc2, ops1, ops2, bA, bB, hbbA, hbbB, ho1, ho2, ht1, ht2, hp1, hp2, hr1, hr2, hext1, hext2, hszA, hszB, hbA, _, hrdA, hrdB⟩ :=
            hlowerAB ha hb
          rw [hbb0] at hbbA hbbB; cases hbbA; cases hbbB
          obtain ⟨rfl, rfl, hvr⟩ := hspec rfl rfl hva hvb
          exact lowerExprL_eval_2arg hrel hext1 hext2 ht1 hp1 ht2 hp2 ho1 ho2 hr1 hr2 hszA hszB hbA hrdA hrdB
            (Or.inl rfl) rfl hvr hwb rfl
        · simp [hww, throw, throwThe, MonadExceptOf.throw] at hdo
  -- Dispatch on `name`
  by_cases hname : name = "Iop_Add8"
  · subst hname; exact hArith .INT_ADD 8 1 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_add8] at hop; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩) rfl
  by_cases hname : name = "Iop_Add32"
  · subst hname; exact hArith .INT_ADD 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_add32] at hop; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos 32)⟩) rfl
  by_cases hname : name = "Iop_Add64"
  · subst hname; exact hArith .INT_ADD 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_add64] at hop; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos 64)⟩) rfl
  by_cases hname : name = "Iop_Sub8"
  · subst hname; exact hArith .INT_SUB 8 1 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_sub8] at hop; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩) rfl
  by_cases hname : name = "Iop_Sub32"
  · subst hname; exact hArith .INT_SUB 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_sub32] at hop; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos 32)⟩) rfl
  by_cases hname : name = "Iop_Sub64"
  · subst hname; exact hArith .INT_SUB 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_sub64] at hop; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos 64)⟩) rfl
  by_cases hname : name = "Iop_Mul8"
  · subst hname; exact hArith .INT_MULT 8 1 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_mul8] at hop; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩) rfl
  by_cases hname : name = "Iop_Mul32"
  · subst hname; exact hArith .INT_MULT 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_mul32] at hop; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos 32)⟩) rfl
  by_cases hname : name = "Iop_Mul64"
  · subst hname; exact hArith .INT_MULT 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_mul64] at hop; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos 64)⟩) rfl
  by_cases hname : name = "Iop_And8"
  · subst hname; exact hArith .INT_AND 8 1 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 _ hvb => by subst h1; subst h2; rw [evalOp_and8] at hop; cases hop; exact ⟨rfl, rfl, Nat.and_lt_two_pow va hvb⟩) rfl
  by_cases hname : name = "Iop_And32"
  · subst hname; exact hArith .INT_AND 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ hvb => by subst h1; subst h2; rw [evalOp_and32] at hop; cases hop; exact ⟨rfl, rfl, Nat.and_lt_two_pow va hvb⟩) rfl
  by_cases hname : name = "Iop_And64"
  · subst hname; exact hArith .INT_AND 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ hvb => by subst h1; subst h2; rw [evalOp_and64] at hop; cases hop; exact ⟨rfl, rfl, Nat.and_lt_two_pow va hvb⟩) rfl
  by_cases hname : name = "Iop_Or8"
  · subst hname; exact hArith .INT_OR 8 1 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 hva hvb => by subst h1; subst h2; rw [evalOp_or8] at hop; cases hop; exact ⟨rfl, rfl, Nat.or_lt_two_pow hva hvb⟩) rfl
  by_cases hname : name = "Iop_Or32"
  · subst hname; exact hArith .INT_OR 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 hva hvb => by subst h1; subst h2; rw [evalOp_or32] at hop; cases hop; exact ⟨rfl, rfl, Nat.or_lt_two_pow hva hvb⟩) rfl
  by_cases hname : name = "Iop_Or64"
  · subst hname; exact hArith .INT_OR 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 hva hvb => by subst h1; subst h2; rw [evalOp_or64] at hop; cases hop; exact ⟨rfl, rfl, Nat.or_lt_two_pow hva hvb⟩) rfl
  by_cases hname : name = "Iop_CmpEQ8"
  · subst hname; exact hCmp .INT_EQUAL 8 1 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_cmpEQ8] at hop; cases hop; exact ⟨rfl, by by_cases h : va = vb <;> simp [Binary.eval, h], by by_cases h : va = vb <;> simp [h]⟩) rfl
  by_cases hname : name = "Iop_CmpEQ32"
  · subst hname; exact hCmp .INT_EQUAL 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_cmpEQ32] at hop; cases hop; exact ⟨rfl, by by_cases h : va = vb <;> simp [Binary.eval, h], by by_cases h : va = vb <;> simp [h]⟩) rfl
  by_cases hname : name = "Iop_CmpEQ64"
  · subst hname; exact hCmp .INT_EQUAL 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_cmpEQ64] at hop; cases hop; exact ⟨rfl, by by_cases h : va = vb <;> simp [Binary.eval, h], by by_cases h : va = vb <;> simp [h]⟩) rfl
  by_cases hname : name = "Iop_CmpNE8"
  · subst hname; exact hCmp .INT_NOTEQUAL 8 1 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_cmpNE8] at hop; cases hop; exact ⟨rfl, by by_cases h : va = vb <;> simp [Binary.eval, h], by by_cases h : va = vb <;> simp [h]⟩) rfl
  by_cases hname : name = "Iop_CmpNE32"
  · subst hname; exact hCmp .INT_NOTEQUAL 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_cmpNE32] at hop; cases hop; exact ⟨rfl, by by_cases h : va = vb <;> simp [Binary.eval, h], by by_cases h : va = vb <;> simp [h]⟩) rfl
  by_cases hname : name = "Iop_CmpNE64"
  · subst hname; exact hCmp .INT_NOTEQUAL 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_cmpNE64] at hop; cases hop; exact ⟨rfl, by by_cases h : va = vb <;> simp [Binary.eval, h], by by_cases h : va = vb <;> simp [h]⟩) rfl
  by_cases hname : name = "Iop_CmpLT32S"
  · subst hname; exact hCmp .INT_SLESS 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_cmpLT32S] at hop; cases hop; exact ⟨rfl, rfl, by split <;> decide⟩) rfl
  by_cases hname : name = "Iop_CmpLT64S"
  · subst hname; exact hCmp .INT_SLESS 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 _ _ => by subst h1; subst h2; rw [evalOp_cmpLT64S] at hop; cases hop; exact ⟨rfl, rfl, by split <;> decide⟩) rfl
  -- Helper for Xor8/32/64
  have hXor : ∀ (w0 bytes0 : Nat),
      (w0 = 8 ∧ bytes0 = 1) ∨ (w0 = 32 ∧ bytes0 = 4) ∨ (w0 = 64 ∧ bytes0 = 8) →
      (do
        let bytes ← bitsToBytes w0
        let (wa, vna, e1) ← lowerExprL e a
        let (wb, vnb, e2) ← lowerExprL e1 b
        unless wa == w0 && wb == w0 do throw (BridgeError.typeMismatch w0 wa)
        let (u, e3) := e2.emitXor bytes vna vnb
        return (w0, u, e3)) = .ok (w, vn, e') →
      (wa' = w0 → wb' = w0 → wr = w0 ∧ vr = va ^^^ vb) →
      ExprSimPost e e' g env sc s0 s2 w wr vr vn := by
    intro w0 bytes0 hw0 hdo hspec
    have hbb0 : bitsToBytes w0 = .ok bytes0 := by rcases hw0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hby0 : bytes0 = 1 ∨ bytes0 = 4 ∨ bytes0 = 8 := by rcases hw0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hmodEq : Vex.bitMod w0 = modulus bytes0 := by rcases hw0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    simp only [hbb0, Except.bind, bind] at hdo
    cases ha : lowerExprL e a with
    | error _ => simp [ha] at hdo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha] at hdo
      cases hb : lowerExprL e1 b with
      | error _ => simp [hb] at hdo
      | ok rb =>
        rcases rb with ⟨wb, vnb, e2⟩
        simp only [hb] at hdo
        by_cases hww : (wa == w0 && wb == w0) = true
        · simp only [hww, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdo
          rcases hdo with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hww
          rcases hww with ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl, rfl, rfl, hva, hvb, sc1, sc2, ops1, ops2, bA, bB, hbbA, hbbB, ho1, ho2, ht1, ht2, hp1, hp2, hr1, hr2, hext1, hext2, hszA, hszB, hbA, hbB, hrdA, hrdB⟩ :=
            hlowerAB ha hb
          rw [hbb0] at hbbA hbbB; cases hbbA; cases hbbB
          obtain ⟨rfl, rfl⟩ := hspec rfl rfl
          obtain ⟨sc3, ops3, ho3, ht3, hp3, hr3, hext3, hsz3, hb3, hrd3⟩ :=
            emitXor_sim hext2.mod8 hext2.tempsBound hby0 hszA hszB (vnBound_mono hext2.le hbA) hbB
              ((hext2.readOld vna hbA).trans hrdA) hrdB (hmodEq ▸ hva) (hmodEq ▸ hvb)
          have hextAll := hext1.trans (hext2.trans hext3)
          exact ⟨rfl, rfl, Nat.xor_lt_two_pow hva hvb, sc3, ops1 ++ ops2 ++ ops3, bytes0, hbb0,
            by rw [ho3, ho2, ho1]; simp [List.append_assoc],
            ht3.trans (ht2.trans ht1), hp3.trans (hp2.trans hp1),
            by rw [runPureOps_append (by rw [runPureOps_append hr1, hr2]), hr3],
            hextAll, hsz3, hb3, hrd3, hrel.extend hextAll (ht3.trans (ht2.trans ht1)) (hp3.trans (hp2.trans hp1))⟩
        · simp [hww, throw, throwThe, MonadExceptOf.throw] at hdo
  by_cases hname : name = "Iop_Xor8"
  · subst hname; exact hXor 8 1 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 => by subst h1; subst h2; rw [evalOp_xor8] at hop; cases hop; exact ⟨rfl, rfl⟩)
  by_cases hname : name = "Iop_Xor32"
  · subst hname; exact hXor 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 => by subst h1; subst h2; rw [evalOp_xor32] at hop; cases hop; exact ⟨rfl, rfl⟩)
  by_cases hname : name = "Iop_Xor64"
  · subst hname; exact hXor 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 => by subst h1; subst h2; rw [evalOp_xor64] at hop; cases hop; exact ⟨rfl, rfl⟩)
  -- Helper for CmpLT32U / CmpLT64U
  have hLtU : ∀ (w0 bytes0 : Nat),
      (w0 = 32 ∧ bytes0 = 4) ∨ (w0 = 64 ∧ bytes0 = 8) →
      (do
        let bytes ← bitsToBytes w0
        let (wa, vna, e1) ← lowerExprL e a
        let (wb, vnb, e2) ← lowerExprL e1 b
        unless wa == w0 && wb == w0 do throw (BridgeError.typeMismatch w0 wa)
        let (u, e3) := e2.emitLtU bytes vna vnb
        return (1, u, e3)) = .ok (w, vn, e') →
      (wa' = w0 → wb' = w0 → wr = 1 ∧ vr = if va < vb then 1 else 0) →
      ExprSimPost e e' g env sc s0 s2 w wr vr vn := by
    intro w0 bytes0 hw0 hdo hspec
    have hbb0 : bitsToBytes w0 = .ok bytes0 := by rcases hw0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hby0 : bytes0 = 1 ∨ bytes0 = 4 ∨ bytes0 = 8 := by rcases hw0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hmodEq : Vex.bitMod w0 = modulus bytes0 := by rcases hw0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    simp only [hbb0, Except.bind, bind] at hdo
    cases ha : lowerExprL e a with
    | error _ => simp [ha] at hdo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha] at hdo
      cases hb : lowerExprL e1 b with
      | error _ => simp [hb] at hdo
      | ok rb =>
        rcases rb with ⟨wb, vnb, e2⟩
        simp only [hb] at hdo
        by_cases hww : (wa == w0 && wb == w0) = true
        · simp only [hww, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdo
          rcases hdo with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hww
          rcases hww with ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl, rfl, rfl, hva, hvb, sc1, sc2, ops1, ops2, bA, bB, hbbA, hbbB, ho1, ho2, ht1, ht2, hp1, hp2, hr1, hr2, hext1, hext2, hszA, hszB, hbA, hbB, hrdA, hrdB⟩ :=
            hlowerAB ha hb
          rw [hbb0] at hbbA hbbB; cases hbbA; cases hbbB
          obtain ⟨rfl, rfl⟩ := hspec rfl rfl
          obtain ⟨sc3, ops3, ho3, ht3, hp3, hr3, hext3, hsz3, hb3, hrd3⟩ :=
            emitLtU_sim hext2.mod8 hext2.tempsBound hby0 hszA hszB (vnBound_mono hext2.le hbA) hbB
              ((hext2.readOld vna hbA).trans hrdA) hrdB (hmodEq ▸ hva) (hmodEq ▸ hvb)
          have hextAll := hext1.trans (hext2.trans hext3)
          exact ⟨rfl, rfl, by split <;> decide, sc3, ops1 ++ ops2 ++ ops3, 1, rfl,
            by rw [ho3, ho2, ho1]; simp [List.append_assoc],
            ht3.trans (ht2.trans ht1), hp3.trans (hp2.trans hp1),
            by rw [runPureOps_append (by rw [runPureOps_append hr1, hr2]), hr3],
            hextAll, hsz3, hb3, hrd3, hrel.extend hextAll (ht3.trans (ht2.trans ht1)) (hp3.trans (hp2.trans hp1))⟩
        · simp [hww, throw, throwThe, MonadExceptOf.throw] at hdo
  by_cases hname : name = "Iop_CmpLT32U"
  · subst hname; exact hLtU 32 4 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 => by subst h1; subst h2; rw [evalOp_cmpLT32U] at hop; cases hop; exact ⟨rfl, rfl⟩)
  by_cases hname : name = "Iop_CmpLT64U"
  · subst hname; exact hLtU 64 8 (Or.inr ⟨rfl, rfl⟩) hlo (fun h1 h2 => by subst h1; subst h2; rw [evalOp_cmpLT64U] at hop; cases hop; exact ⟨rfl, rfl⟩)
  -- Helper for Shr8/32/64
  have hShr : ∀ (w0 bytes0 : Nat),
      (w0 = 8 ∧ bytes0 = 1) ∨ (w0 = 32 ∧ bytes0 = 4) ∨ (w0 = 64 ∧ bytes0 = 8) →
      (do
        let bytes ← bitsToBytes w0
        let (wa, vna, e1) ← lowerExprL e a
        let (wb, vnb, e2) ← lowerExprL e1 b
        unless wa == w0 && wb == 8 do throw (BridgeError.typeMismatch w0 wa)
        let some ub := provedUpperBound e2.tmps b | throw (BridgeError.unboundedShift w0)
        unless ub ≤ w0 do throw (BridgeError.unboundedShift w0)
        let (u, e3) := e2.freshU bytes
        return (w0, u, e3.addOp (.binary .INT_RIGHT u vna vnb))) = .ok (w, vn, e') →
      (wa' = w0 → wb' = 8 → vb < w0 ∧ wr = w0 ∧ vr = va / 2 ^ vb) →
      ExprSimPost e e' g env sc s0 s2 w wr vr vn := by
    intro w0 bytes0 hw0 hdo hspec
    have hbb0 : bitsToBytes w0 = .ok bytes0 := by rcases hw0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hby0 : bytes0 = 1 ∨ bytes0 = 4 ∨ bytes0 = 8 := by rcases hw0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hw8 : 8 * bytes0 = w0 := by rcases hw0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    simp only [hbb0, Except.bind, bind] at hdo
    cases ha : lowerExprL e a with
    | error _ => simp [ha] at hdo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha] at hdo
      cases hb : lowerExprL e1 b with
      | error _ => simp [hb] at hdo
      | ok rb =>
        rcases rb with ⟨wb, vnb, e2⟩
        simp only [hb] at hdo
        by_cases hww : (wa == w0 && wb == 8) = true
        · simp only [hww, ↓reduceIte, pure, Except.pure] at hdo
          simp only [Bool.and_eq_true, beq_iff_eq] at hww
          have hwaEq : wa = w0 := hww.1
          have hwbEq : wb = 8 := hww.2
          subst wa; subst wb
          cases hub : provedUpperBound e2.tmps b with
          | none => simp [hub, throw, throwThe, MonadExceptOf.throw] at hdo
          | some ub =>
            simp only [hub] at hdo
            by_cases hle : ub ≤ w0
            · simp only [hle, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hdo
              obtain ⟨hwEq, hvnEq, heEq⟩ := hdo
              subst w; subst vn; subst e'
              obtain ⟨rfl, rfl, rfl, rfl, hva, _, sc1, sc2, ops1, ops2, bA, bB, hbbA, hbbB, ho1, ho2, ht1, ht2, hp1, hp2, hr1, hr2, hext1, hext2, hszA, hszB, hbA, _, hrdA, hrdB⟩ :=
                hlowerAB ha hb
              rw [hbb0] at hbbA; cases hbbA; cases hbbB
              obtain ⟨hvbLt, rfl, rfl⟩ := hspec rfl rfl
              exact lowerExprL_eval_2arg hrel hext1 hext2 ht1 hp1 ht2 hp2 ho1 ho2 hr1 hr2 hszA hszB hbA hrdA hrdB
                hby0 hbb0 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva) (by simp [Binary.widths])
                (by simp [Binary.eval, hw8, hvbLt])
            · simp [hle, throw, throwThe, MonadExceptOf.throw] at hdo
        · simp [hww, throw, throwThe, MonadExceptOf.throw] at hdo
  by_cases hname : name = "Iop_Shr8"
  · subst hname
    refine hShr 8 1 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 => ?_)
    subst h1; subst h2
    by_cases hlt : vb < 8
    · rw [evalOp_shr8 va vb hlt] at hop; cases hop; exact ⟨hlt, rfl, rfl⟩
    · change (if vb < 8 then Except.ok (8, va / 2 ^ vb) else Except.error (Vex.Fault.shiftOutOfRange 8 vb)) = _ at hop
      simp [hlt] at hop
  by_cases hname : name = "Iop_Shr32"
  · subst hname
    refine hShr 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 => ?_)
    subst h1; subst h2
    by_cases hlt : vb < 32
    · rw [evalOp_shr32 va vb hlt] at hop; cases hop; exact ⟨hlt, rfl, rfl⟩
    · change (if vb < 32 then Except.ok (32, va / 2 ^ vb) else Except.error (Vex.Fault.shiftOutOfRange 32 vb)) = _ at hop
      simp [hlt] at hop
  by_cases hname : name = "Iop_Shr64"
  · subst hname
    refine hShr 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 => ?_)
    subst h1; subst h2
    by_cases hlt : vb < 64
    · rw [evalOp_shr64 va vb hlt] at hop; cases hop; exact ⟨hlt, rfl, rfl⟩
    · change (if vb < 64 then Except.ok (64, va / 2 ^ vb) else Except.error (Vex.Fault.shiftOutOfRange 64 vb)) = _ at hop
      simp [hlt] at hop
  -- Helper for Shl8/32/64 (constant shift via INT_MULT (2^amt))
  have hShl : ∀ (w0 bytes0 : Nat),
      (w0 = 8 ∧ bytes0 = 1) ∨ (w0 = 32 ∧ bytes0 = 4) ∨ (w0 = 64 ∧ bytes0 = 8) →
      (do
        let bytes ← bitsToBytes w0
        let (wa, vna, e1) ← lowerExprL e a
        unless wa == w0 do throw (BridgeError.typeMismatch w0 wa)
        let some amt := isConstVal b 8 | throw BridgeError.dynamicShiftUnsupported
        unless amt < w0 do throw (BridgeError.badConst 8 amt)
        let (u, e2) := e1.freshU bytes
        return (w0, u, e2.addOp (.binary .INT_MULT u vna (.k bytes (2 ^ amt))))) = .ok (w, vn, e') →
      (wa' = w0 → wb' = 8 → vb < w0 → wr = w0 ∧ vr = (va * 2 ^ vb) % Vex.bitMod w0) →
      ExprSimPost e e' g env sc s0 s2 w wr vr vn := by
    intro w0 bytes0 hw0 hdo hspec
    have hbb0 : bitsToBytes w0 = .ok bytes0 := by rcases hw0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hby0 : bytes0 = 1 ∨ bytes0 = 4 ∨ bytes0 = 8 := by rcases hw0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hmodEq : modulus bytes0 = Vex.bitMod w0 := by rcases hw0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    simp only [hbb0, Except.bind, bind] at hdo
    cases ha : lowerExprL e a with
    | error _ => simp [ha] at hdo
    | ok ra =>
      rcases ra with ⟨wa, vna, e1⟩
      simp only [ha] at hdo
      by_cases hwa : (wa == w0) = true
      · have hwa' : wa = w0 := by simpa using hwa
        subst wa
        simp only [hwa, ↓reduceIte] at hdo
        cases hic : isConstVal b 8 with
        | none => simp [hic, throw, throwThe, MonadExceptOf.throw] at hdo
        | some amt =>
          simp only [hic] at hdo
          by_cases halt : amt < w0
          · simp only [halt, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdo
            obtain ⟨hwEq, hvnEq, heEq⟩ := hdo
            subst w; subst vn; subst e'
            obtain ⟨hbEq, hamt8⟩ := isConstVal_some hic
            obtain ⟨hwa'Eq, hs1Eq, hva, sc1, ops1, bA, hbbA, ho1, ht1, hp1, hr1, hext1, hszA, _, hrdA, _⟩ := ihA ha
            subst wa'; subst s1
            rw [hbb0] at hbbA; cases hbbA
            rw [hbEq] at hevB
            simp only [Vex.evalExpr, Vex.validWidth, hamt8, ↓reduceIte] at hevB
            obtain ⟨hwb8, hvbAmt, hs2Eq⟩ : 8 = wb' ∧ amt = vb ∧ s0 = s2 := by
              cases hevB; exact ⟨rfl, rfl, rfl⟩
            subst wb'; subst vb; subst s2
            obtain ⟨hwrEq, hvrEq⟩ := hspec rfl rfl halt
            subst wr; subst vr
            have hpowLt : 2 ^ amt < modulus bytes0 := by
              rw [hmodEq]; exact Nat.pow_lt_pow_right (by decide) halt
            let sc2 : Scratch := { sc1 with temps := (e1.nextU, bytes0, (va * 2 ^ amt) % Vex.bitMod w0) :: sc1.temps }
            have he2 := scratchExt_alloc hext1.mod8 hext1.tempsBound bytes0 ((va * 2 ^ amt) % Vex.bitMod w0)
            have hrun2 : runPureOps [.binary .INT_MULT (.u e1.nextU bytes0) vna (.k bytes0 (2 ^ amt))] sc1 = .ok sc2 := by
              rw [runPureOps_binary .INT_MULT ((va * 2 ^ amt) % Vex.bitMod w0) hrdA
                (scratch_read_k hby0 hpowLt) (scratch_write_u hext1.mod8 hby0)
                (by rw [hszA]; simp [Binary.widths, Varnode.size]) (by rw [hszA]; simp [Binary.eval, hmodEq])]
              rfl
            have hext12 := hext1.trans he2
            exact ⟨rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos w0), sc2,
              ops1 ++ [.binary .INT_MULT (.u e1.nextU bytes0) vna (.k bytes0 (2 ^ amt))], bytes0, hbb0,
              by dsimp [EmitL.freshU, EmitL.addOp]; rw [ho1, List.append_assoc], ht1, hp1,
              by rw [runPureOps_append hr1, hrun2], hext12, rfl,
              fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOp]; omega,
              scratch_read_u_eq, hrel.extend hext12 ht1 hp1⟩
          · simp [halt, throw, throwThe, MonadExceptOf.throw] at hdo
      · simp [hwa, throw, throwThe, MonadExceptOf.throw] at hdo
  by_cases hname : name = "Iop_Shl8"
  · subst hname; exact hShl 8 1 (Or.inl ⟨rfl, rfl⟩) hlo (fun h1 h2 hlt => by subst h1; subst h2; rw [evalOp_shl8 va vb hlt] at hop; cases hop; exact ⟨rfl, rfl⟩)
  by_cases hname : name = "Iop_Shl32"
  · subst hname; exact hShl 32 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlo (fun h1 h2 hlt => by subst h1; subst h2; rw [evalOp_shl32 va vb hlt] at hop; cases hop; exact ⟨rfl, rfl⟩)
  by_cases hname : name = "Iop_Shl64"
  · subst hname; exact hShl 64 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlo (fun h1 h2 hlt => by subst h1; subst h2; rw [evalOp_shl64 va vb hlt] at hop; cases hop; exact ⟨rfl, rfl⟩)
  -- Remaining unknown 2-arg ops fail in `Vex.evalOp` or `lowerOpL`
  have hmem := evalOp_2arg_mem hop
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | contradiction | (have hno : lowerOpL e _ [a, b] = .error (.unsupportedOp _ 2) := rfl; rw [hno] at hlo; cases hlo)

/-- Structural depth for fast termination of `lowerExprL_sim`. -/
def exprDepth : Vex.Raw.Expr → Nat
  | .const _ _ | .get _ _ | .tmp _ | .«opaque» _ _ => 1
  | .load _ _ a => exprDepth a + 1
  | .ite c t f => exprDepth c + exprDepth t + exprDepth f + 1
  | .op _ args | .ccall _ _ args => exprListDepth args + 1
where
  exprListDepth : List Vex.Raw.Expr → Nat
  | [] => 0
  | x :: xs => exprDepth x + exprListDepth xs

/-- Soundness of `provedUpperBound`: whenever `provedUpperBound e.tmps expr = some k`,
any evaluation of `expr` under a related VEX environment yields a value strictly `< k`. -/
theorem provedUpperBound_sound (expr : Vex.Raw.Expr)
    {e : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Scratch} {s0 s' : State}
    {k w v : Nat}
    (hrel : VexEmitLRel e g env sc)
    (hbd : provedUpperBound e.tmps expr = some k)
    (hev : Vex.evalExpr .regOnly {} g env s0 expr = .ok (w, v, s')) :
    v < k := by
  have hAnd : ∀ (w0 : Nat) (a b : Vex.Raw.Expr),
      (w0 = 8 ∨ w0 = 32 ∨ w0 = 64) →
      (if let some m := isConstVal b w0 then some (m + 1)
       else if let some m := isConstVal a w0 then some (m + 1) else none) = some k →
      ∀ {va vb : Nat} {s1 s2 : State},
        Vex.evalExpr .regOnly {} g env s0 a = .ok (w0, va, s1) →
        Vex.evalExpr .regOnly {} g env s1 b = .ok (w0, vb, s2) →
        va &&& vb < k := by
    intro w0 a b hw0 hif va vb s1 s2 ha hb
    have hvw : Vex.validWidth w0 = true := by rcases hw0 with rfl | rfl | rfl <;> rfl
    cases hicB : isConstVal b w0 with
    | some m =>
      simp only [hicB, Option.some.injEq] at hif; subst hif
      obtain ⟨rfl, hm⟩ := isConstVal_some hicB
      simp only [Vex.evalExpr, hvw, hm, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hb
      rcases hb with ⟨_, rfl, _⟩
      have := Nat.and_le_right (n := va) (m := m); omega
    | none =>
      simp only [hicB] at hif
      cases hicA : isConstVal a w0 with
      | none => simp [hicA] at hif
      | some m =>
        simp only [hicA, Option.some.injEq] at hif; subst hif
        obtain ⟨rfl, hm⟩ := isConstVal_some hicA
        simp only [Vex.evalExpr, hvw, hm, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ha
        rcases ha with ⟨_, rfl, _⟩
        have := Nat.and_le_left (n := m) (m := vb); omega
  unfold provedUpperBound at hbd
  split at hbd
  · rename_i cw cv
    by_cases hc : (Vex.validWidth cw && decide (cv < Vex.bitMod cw)) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hbd; subst hbd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Vex.evalExpr, hc.1, hc.2, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨_, rfl, _⟩; omega
    · simp [hc] at hbd
  · rename_i id
    have ht := hrel.tmpsRel id
    cases hf : e.tmps.find? (·.1 == id) with
    | none => simp [hf] at hbd
    | some p =>
      rcases p with ⟨_, tb⟩; simp only [hf] at hbd ht
      cases tb with
      | val tw toff bnd =>
        cases bnd with
        | none => cases hbd
        | some k0 =>
          simp only [Option.some.injEq] at hbd; subst hbd
          obtain ⟨tv, _, _, hlu, _, htb, _, _⟩ := ht
          simp only [Vex.evalExpr, hlu, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨_, rfl, _⟩
          exact htb k0 rfl
      | _ => cases hbd
  · rename_i a b
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .regOnly {} g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hb : Vex.evalExpr .regOnly {} g env s1 b with
      | error _ => simp [hb] at hev
      | ok p2 =>
        rcases p2 with ⟨wb, vb, s2⟩; simp only [hb] at hev
        cases hop : Vex.evalOp "Iop_And8" [(wa, va), (wb, vb)] with
        | error _ => simp [hop] at hev
        | ok pr =>
          rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨_, rfl, _⟩
          unfold Vex.evalOp at hop; split at hop
          all_goals try (rename_i heq; simp at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
          all_goals first | cases hop | (split at hop <;> cases hop)
          exact hAnd 8 a b (Or.inl rfl) hbd ha hb
  · rename_i a b
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .regOnly {} g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hb : Vex.evalExpr .regOnly {} g env s1 b with
      | error _ => simp [hb] at hev
      | ok p2 =>
        rcases p2 with ⟨wb, vb, s2⟩; simp only [hb] at hev
        cases hop : Vex.evalOp "Iop_And32" [(wa, va), (wb, vb)] with
        | error _ => simp [hop] at hev
        | ok pr =>
          rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨_, rfl, _⟩
          unfold Vex.evalOp at hop; split at hop
          all_goals try (rename_i heq; simp at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
          all_goals first | cases hop | (split at hop <;> cases hop)
          exact hAnd 32 a b (Or.inr (Or.inl rfl)) hbd ha hb
  · rename_i a b
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .regOnly {} g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hb : Vex.evalExpr .regOnly {} g env s1 b with
      | error _ => simp [hb] at hev
      | ok p2 =>
        rcases p2 with ⟨wb, vb, s2⟩; simp only [hb] at hev
        cases hop : Vex.evalOp "Iop_And64" [(wa, va), (wb, vb)] with
        | error _ => simp [hop] at hev
        | ok pr =>
          rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨_, rfl, _⟩
          unfold Vex.evalOp at hop; split at hop
          all_goals try (rename_i heq; simp at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
          all_goals first | cases hop | (split at hop <;> cases hop)
          exact hAnd 64 a b (Or.inr (Or.inr rfl)) hbd ha hb
  · rename_i a
    cases hbd
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .regOnly {} g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hop : Vex.evalOp "Iop_1Uto8" [(wa, va)] with
      | error _ => simp [hop] at hev
      | ok pr =>
        rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨_, rfl, _⟩
        unfold Vex.evalOp at hop; split at hop
        all_goals try (rename_i heq; simp at heq; rcases heq with ⟨rfl, rfl⟩)
        all_goals first | cases hop | (split at hop <;> cases hop)
        exact Nat.mod_lt _ (by decide)
  · rename_i a
    cases hbd
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .regOnly {} g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hop : Vex.evalOp "Iop_1Uto32" [(wa, va)] with
      | error _ => simp [hop] at hev
      | ok pr =>
        rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨_, rfl, _⟩
        unfold Vex.evalOp at hop; split at hop
        all_goals try (rename_i heq; simp at heq; rcases heq with ⟨rfl, rfl⟩)
        all_goals first | cases hop | (split at hop <;> cases hop)
        exact Nat.mod_lt _ (by decide)
  · rename_i a
    cases hbd
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .regOnly {} g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hop : Vex.evalOp "Iop_1Uto64" [(wa, va)] with
      | error _ => simp [hop] at hev
      | ok pr =>
        rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨_, rfl, _⟩
        unfold Vex.evalOp at hop; split at hop
        all_goals try (rename_i heq; simp at heq; rcases heq with ⟨rfl, rfl⟩)
        all_goals first | cases hop | (split at hop <;> cases hop)
        exact Nat.mod_lt _ (by decide)
  · rename_i x
    cases hx : provedUpperBound e.tmps x with
    | none => simp [hx] at hbd
    | some kx =>
      simp only [hx] at hbd
      by_cases hle : kx ≤ 256
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hbd; subst hbd
        simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
        cases ha : Vex.evalExpr .regOnly {} g env s0 x with
        | error _ => simp [ha] at hev
        | ok p1 =>
          rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
          have hva := provedUpperBound_sound x hrel hx ha
          cases hop : Vex.evalOp "Iop_64to8" [(wa, va)] with
          | error _ => simp [hop] at hev
          | ok pr =>
            rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨_, rfl, _⟩
            unfold Vex.evalOp at hop; split at hop
            all_goals try (rename_i heq; simp at heq; rcases heq with ⟨rfl, rfl⟩)
            all_goals first | cases hop | (split at hop <;> cases hop)
            rw [Nat.mod_eq_of_lt (by omega)]; exact hva
      · simp [hle] at hbd
  · rename_i x
    cases hx : provedUpperBound e.tmps x with
    | none => simp [hx] at hbd
    | some kx =>
      simp only [hx] at hbd
      by_cases hle : kx ≤ 256
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hbd; subst hbd
        simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
        cases ha : Vex.evalExpr .regOnly {} g env s0 x with
        | error _ => simp [ha] at hev
        | ok p1 =>
          rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
          have hva := provedUpperBound_sound x hrel hx ha
          cases hop : Vex.evalOp "Iop_32to8" [(wa, va)] with
          | error _ => simp [hop] at hev
          | ok pr =>
            rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨_, rfl, _⟩
            unfold Vex.evalOp at hop; split at hop
            all_goals try (rename_i heq; simp at heq; rcases heq with ⟨rfl, rfl⟩)
            all_goals first | cases hop | (split at hop <;> cases hop)
            rw [Nat.mod_eq_of_lt (by omega)]; exact hva
      · simp [hle] at hbd
  · rename_i cE tE fE
    cases ht : provedUpperBound e.tmps tE with
    | none => simp [ht] at hbd
    | some kt =>
      cases hf : provedUpperBound e.tmps fE with
      | none => simp [ht, hf] at hbd
      | some kf =>
        simp only [ht, hf, Option.some.injEq] at hbd; subst hbd
        simp only [Vex.evalExpr, Except.bind, bind, pure, Except.pure] at hev
        cases h1 : Vex.evalExpr .regOnly {} g env s0 cE with
        | error _ => simp [h1] at hev
        | ok p1 =>
          rcases p1 with ⟨cw, vc, s1⟩; simp only [h1] at hev
          by_cases hc1 : (cw == 1) = true
          · simp only [hc1, ↓reduceIte] at hev
            cases h2 : Vex.evalExpr .regOnly {} g env s1 tE with
            | error _ => simp [h2] at hev
            | ok p2 =>
              rcases p2 with ⟨tw, vt, s2⟩; simp only [h2] at hev
              cases h3 : Vex.evalExpr .regOnly {} g env s2 fE with
              | error _ => simp [h3] at hev
              | ok p3 =>
                rcases p3 with ⟨fw, vf, s3⟩; simp only [h3] at hev
                by_cases htf : (tw == fw) = true
                · simp only [htf, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨_, rfl, _⟩
                  have hltT := provedUpperBound_sound tE hrel ht h2
                  have hltF := provedUpperBound_sound fE hrel hf h3
                  split <;> omega
                · simp [htf, throw, throwThe, MonadExceptOf.throw] at hev
          · simp [hc1, throw, throwThe, MonadExceptOf.throw] at hev
  · cases hbd
termination_by exprDepth expr
decreasing_by all_goals (try subst_vars; simp only [exprDepth, exprDepth.exprListDepth]; omega)

/-- General semantic preservation for `lowerExprL` over *arbitrary* VEX expressions. -/
theorem lowerExprL_sim (expr : Vex.Raw.Expr)
    {e e' : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Scratch} {s0 s' : State}
    {w w' v : Nat} {vn : Varnode}
    (hrel : VexEmitLRel e g env sc)
    (hlo : lowerExprL e expr = .ok (w, vn, e'))
    (hev : Vex.evalExpr .regOnly {} g env s0 expr = .ok (w', v, s')) :
    ExprSimPost e e' g env sc s0 s' w w' v vn := by
  match expr with
  | .const cw cv =>
    simp only [lowerExprL] at hlo
    by_cases hwv : Vex.validWidth cw = true
    · simp only [hwv, ↓reduceIte, Except.bind, bind, pure, Except.pure] at hlo
      by_cases hlt : cv < Vex.bitMod cw
      · simp only [hlt, ↓reduceIte] at hlo
        cases hbb : bitsToBytes cw with
        | error _ => simp [hbb] at hlo
        | ok bytes =>
          simp only [hbb, Except.ok.injEq, Prod.mk.injEq] at hlo
          rcases hlo with ⟨rfl, rfl, rfl⟩
          simp only [Vex.evalExpr, hwv, hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          have ⟨hby, hmod⟩ := bitsToBytes_valid hbb
          exact ⟨rfl, rfl, hlt, sc, [], bytes, hbb, by simp, rfl, rfl, rfl,
            ScratchExt.refl hrel.nextU_mod hrel.tempsBound, rfl, (fun _ _ h => by cases h),
            scratch_read_k hby (Nat.lt_of_lt_of_le hlt hmod), hrel⟩
      · simp [hlt, throw, throwThe, MonadExceptOf.throw] at hlo
    · simp [hwv, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hlo
  | .get offset gw =>
    simp only [lowerExprL] at hlo
    by_cases hrip : offset == Vex.offRIP
    · simp [hrip, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hlo
    simp only [hrip, Bool.false_eq_true, ↓reduceIte] at hlo
    by_cases hrdi : (offset == Vex.offRDI && gw == 64) = true
    · simp only [hrdi, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
      rcases hlo with ⟨rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hrdi
      rcases hrdi with ⟨rfl, rfl⟩
      simp only [Vex.evalExpr, Vex.Guest.read, Vex.offRDI, Vex.offRIP, Vex.offRAX, Vex.offRCX,
        Vex.offRDX, Vex.offRSP, Vex.offRSI, Except.bind, bind, pure, Except.pure] at hev
      cases hev
      let sc1 : Scratch := { sc with temps := (e.nextU, 8, g.rdi) :: sc.temps }
      have he1 := scratchExt_alloc hrel.nextU_mod hrel.tempsBound 8 g.rdi
      have hrun : runPureOps [.unary .COPY (.u e.nextU 8) .RDI] sc = .ok sc1 := by
        rw [runPureOps_unary .COPY g.rdi (by simp [Scratch.read, hrel.rdi_eq])
          (scratch_write_u hrel.nextU_mod (Or.inr (Or.inr rfl))) (by rfl) rfl]
        rfl
      exact ⟨rfl, rfl, hrel.rdi_lt, sc1, _, 8, rfl, rfl, rfl, rfl, hrun, he1, rfl,
        fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOp]; omega,
        scratch_read_u_eq, hrel.extend he1 rfl rfl⟩
    simp only [hrdi, Bool.false_eq_true, ↓reduceIte] at hlo
    by_cases hrax : (offset == Vex.offRAX && gw == 64) = true
    · simp only [hrax, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
      rcases hlo with ⟨rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hrax
      rcases hrax with ⟨rfl, rfl⟩
      simp only [Vex.evalExpr, Vex.Guest.read, Vex.offRAX, Vex.offRIP, Except.bind, bind, pure,
        Except.pure] at hev
      cases hev
      let sc1 : Scratch := { sc with temps := (e.nextU, 8, g.rax) :: sc.temps }
      have he1 := scratchExt_alloc hrel.nextU_mod hrel.tempsBound 8 g.rax
      have hrun : runPureOps [.unary .COPY (.u e.nextU 8) .RAX] sc = .ok sc1 := by
        rw [runPureOps_unary .COPY g.rax (by simp [Scratch.read, hrel.rax_eq])
          (scratch_write_u hrel.nextU_mod (Or.inr (Or.inr rfl))) (by rfl) rfl]
        rfl
      exact ⟨rfl, rfl, hrel.rax_lt, sc1, _, 8, rfl, rfl, rfl, rfl, hrun, he1, rfl,
        fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOp]; omega,
        scratch_read_u_eq, hrel.extend he1 rfl rfl⟩
    simp only [hrax, Bool.false_eq_true, ↓reduceIte] at hlo
    by_cases heax : (offset == Vex.offRAX && gw == 32) = true
    · simp only [heax, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
      rcases hlo with ⟨rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at heax
      rcases heax with ⟨rfl, rfl⟩
      simp only [Vex.evalExpr, Vex.Guest.read, Vex.offRAX, Vex.offRIP, Except.bind, bind, pure,
        Except.pure] at hev
      cases hev
      let sc1 : Scratch := { sc with temps := (e.nextU, 4, g.rax % Vex.bitMod 32) :: sc.temps }
      have he1 := scratchExt_alloc hrel.nextU_mod hrel.tempsBound 4 (g.rax % Vex.bitMod 32)
      have hrun : runPureOps [.unary .COPY (.u e.nextU 4) .EAX] sc = .ok sc1 := by
        rw [runPureOps_unary .COPY (g.rax % Vex.bitMod 32)
          (by simp [Scratch.read, hrel.rax_eq, modulus, Vex.bitMod])
          (scratch_write_u hrel.nextU_mod (Or.inr (Or.inl rfl))) (by rfl) rfl]
        rfl
      exact ⟨rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos 32), sc1, _, 4, rfl, rfl, rfl, rfl, hrun, he1, rfl,
        fun off _ heq => by cases heq; dsimp [EmitL.freshU, EmitL.addOp]; omega,
        scratch_read_u_eq, hrel.extend he1 rfl rfl⟩
    simp [heax, throw, throwThe, MonadExceptOf.throw] at hlo
  | .tmp id =>
    simp only [lowerExprL] at hlo
    cases hf : e.tmps.find? (·.1 == id) with
    | none => simp [hf] at hlo
    | some p =>
      rcases p with ⟨k, tb⟩
      simp only [hf] at hlo
      cases tb with
      | val tw toff _ =>
        cases hbb : bitsToBytes tw with
        | error _ => simp [hbb, Except.bind, bind] at hlo
        | ok bytes =>
          simp only [hbb, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
          rcases hlo with ⟨rfl, rfl, rfl⟩
          have ht := hrel.tmpsRel id
          rw [hf] at ht
          obtain ⟨tv, bytes', hbb', hlu, hlt, _, hoff, hrd⟩ := ht
          rw [hbb] at hbb'; cases hbb'
          simp only [Vex.evalExpr, hlu, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, rfl, hlt, sc, [], bytes, hbb, by simp, rfl, rfl, rfl,
            ScratchExt.refl hrel.nextU_mod hrel.tempsBound, rfl,
            fun off _ heq => by cases heq; exact hoff, hrd, hrel⟩
      | ccNdepReg | ccOpReg | ccDep1Reg | ccDep2Reg | staleCCReg =>
        simp [throw, throwThe, MonadExceptOf.throw] at hlo
  | .load endian _ _ =>
    simp only [lowerExprL] at hlo
    split at hlo <;> cases hlo
  | .ite cE tE fE =>
    simp only [lowerExprL] at hlo
    cases hc : lowerExprL e cE with
    | error _ => simp [hc, Except.bind, bind] at hlo
    | ok rc =>
      rcases rc with ⟨cw, cV, e1⟩
      simp only [hc, Except.bind, bind] at hlo
      by_cases hcw : (cw == 1) = true
      · have hcw1 : cw = 1 := by simpa using hcw
        subst hcw1
        simp only [hcw, ↓reduceIte, pure, Except.pure] at hlo
        cases ht : lowerExprL e1 tE with
        | error _ => simp [ht] at hlo
        | ok rt =>
          rcases rt with ⟨tw, tV, e2⟩
          simp only [ht] at hlo
          cases hf : lowerExprL e2 fE with
          | error _ => simp [hf] at hlo
          | ok rf =>
            rcases rf with ⟨fw, fV, e3⟩
            simp only [hf] at hlo
            by_cases htf : (tw == fw) = true
            · have htf' : tw = fw := by simpa using htf
              subst htf'
              simp only [htf, ↓reduceIte] at hlo
              cases hbb : bitsToBytes tw with
              | error _ => simp [hbb] at hlo
              | ok bytes =>
                simp only [hbb, Except.ok.injEq, Prod.mk.injEq] at hlo
                rcases hlo with ⟨rfl, rfl, rfl⟩
                simp only [Vex.evalExpr, Except.bind, bind, pure, Except.pure] at hev
                cases hevC : Vex.evalExpr .regOnly {} g env s0 cE with
                | error _ => simp [hevC] at hev
                | ok pC =>
                  rcases pC with ⟨cw', vc, s1⟩
                  simp only [hevC] at hev
                  by_cases hcw' : (cw' == 1) = true
                  · simp only [hcw', ↓reduceIte] at hev
                    cases hevT : Vex.evalExpr .regOnly {} g env s1 tE with
                    | error _ => simp [hevT] at hev
                    | ok pT =>
                      rcases pT with ⟨tw', vt, s2⟩
                      simp only [hevT] at hev
                      cases hevF : Vex.evalExpr .regOnly {} g env s2 fE with
                      | error _ => simp [hevF] at hev
                      | ok pF =>
                        rcases pF with ⟨fw', vf, s3⟩
                        simp only [hevF] at hev
                        by_cases htf' : (tw' == fw') = true
                        · simp only [htf', ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hev
                          rcases hev with ⟨rfl, rfl, rfl⟩
                          obtain ⟨_, rfl, hvc, sc1, ops1, bC, hbbC, ho1, ht1, hp1, hrun1, hext1, hszC, hbC, hrdC, hrel1⟩ :=
                            lowerExprL_sim cE hrel hc hevC
                          cases hbbC
                          obtain ⟨rfl, rfl, hvt, sc2, ops2, bT, hbbT, ho2, ht2, hp2, hrun2, hext2, hszT, hbT, hrdT, hrel2⟩ :=
                            lowerExprL_sim tE hrel1 ht hevT
                          rw [hbb] at hbbT; cases hbbT
                          obtain ⟨_, rfl, hvf, sc3, ops3, bF, hbbF, ho3, ht3, hp3, hrun3, hext3, hszF, hbF, hrdF, hrel3⟩ :=
                            lowerExprL_sim fE hrel2 hf hevF
                          rw [hbb] at hbbF; cases hbbF
                          have ⟨hby, hmod⟩ := bitsToBytes_valid hbb
                          have hrdC3 : sc3.read cV = .ok vc := ((hext2.trans hext3).readOld cV hbC).trans hrdC
                          have hrdT3 : sc3.read tV = .ok vt := (hext3.readOld tV hbT).trans hrdT
                          obtain ⟨sc4, ops4, ho4, ht4, hp4, hrun4, hext4, hsz4, hb4, hrd4⟩ :=
                            emitIte_sim hext3.mod8 hext3.tempsBound hby hszC hszT hszF
                              (vnBound_mono (hext2.trans hext3).le hbC) (vnBound_mono hext3.le hbT) hbF
                              hrdC3 hrdT3 hrdF hvc (Nat.lt_of_lt_of_le hvt hmod) (Nat.lt_of_lt_of_le hvf hmod)
                          have hextAll := hext1.trans (hext2.trans (hext3.trans hext4))
                          have htAll : (e3.emitIte bytes cV tV fV).2.tmps = e.tmps := ht4.trans (ht3.trans (ht2.trans ht1))
                          have hpAll : (e3.emitIte bytes cV tV fV).2.pending = e.pending := hp4.trans (hp3.trans (hp2.trans hp1))
                          refine ⟨rfl, rfl, by cases (vc == 1) <;> assumption,
                            sc4, ops1 ++ ops2 ++ ops3 ++ ops4, bytes, hbb,
                            by rw [ho4, ho3, ho2, ho1]; simp [List.append_assoc],
                            htAll, hpAll,
                            by rw [runPureOps_append (by rw [runPureOps_append (by rw [runPureOps_append hrun1, hrun2]), hrun3]), hrun4],
                            hextAll, hsz4, hb4, hrd4, hrel.extend hextAll htAll hpAll⟩
                        · simp [htf', throw, throwThe, MonadExceptOf.throw] at hev
                  · simp [hcw', throw, throwThe, MonadExceptOf.throw] at hev
            · simp [htf, throw, throwThe, MonadExceptOf.throw] at hlo
      · simp [hcw, throw, throwThe, MonadExceptOf.throw] at hlo
  | .ccall callee rw [condE, opE, d1E, d2E, ndE] =>
    unfold lowerExprL at hlo
    by_cases hcal : (callee == "amd64g_calculate_condition" && rw == 64) = true
    · simp only [hcal, ↓reduceIte, Except.bind, bind, pure, Except.pure] at hlo
      simp only [Bool.and_eq_true, beq_iff_eq] at hcal
      rcases hcal with ⟨rfl, rfl⟩
      cases hcond : isConstVal condE 64 with
      | none => simp [hcond, throw, throwThe, MonadExceptOf.throw] at hlo
      | some cond =>
        simp only [hcond] at hlo
        obtain ⟨rfl, hcondLt⟩ := isConstVal_some hcond
        have hvw64 : Vex.validWidth 64 = true := rfl
        simp only [Vex.evalExpr, Vex.evalExprList, hvw64, hcondLt, ↓reduceIte,
          Except.bind, bind, pure, Except.pure] at hev
        cases hevOp : Vex.evalExpr .regOnly {} g env s0 opE with
        | error _ => simp [hevOp] at hev
        | ok pOp =>
          rcases pOp with ⟨wOp, vOp, s1⟩
          simp only [hevOp] at hev
          cases hevD1 : Vex.evalExpr .regOnly {} g env s1 d1E with
          | error _ => simp [hevD1] at hev
          | ok pD1 =>
            rcases pD1 with ⟨wD1, vD1, s2⟩
            simp only [hevD1] at hev
            cases hevD2 : Vex.evalExpr .regOnly {} g env s2 d2E with
            | error _ => simp [hevD2] at hev
            | ok pD2 =>
              rcases pD2 with ⟨wD2, vD2, s3⟩
              simp only [hevD2] at hev
              cases hevNd : Vex.evalExpr .regOnly {} g env s3 ndE with
              | error _ => simp [hevNd] at hev
              | ok pNd =>
                rcases pNd with ⟨wNd, vNd, s4⟩
                simp only [hevNd] at hev
                by_cases harch : (isCCRegMarker e Vex.offCCOp .ccOpReg opE &&
                    isCCRegMarker e Vex.offCCDep1 .ccDep1Reg d1E &&
                    isCCRegMarker e Vex.offCCDep2 .ccDep2Reg d2E &&
                    isCCRegMarker e Vex.offCCNdep .ccNdepReg ndE) = true
                · simp only [harch, ↓reduceIte] at hlo
                  by_cases hpemp : e.pending.isEmpty = true
                  · simp only [hpemp, ↓reduceIte] at hlo
                    cases hac : e.emitArchCond cond with
                    | error _ => simp [hac] at hlo
                    | ok rac =>
                      rcases rac with ⟨u8, e1⟩
                      simp only [hac, Except.ok.injEq, Prod.mk.injEq] at hlo
                      rcases hlo with ⟨rfl, rfl, rfl⟩
                      simp only [Bool.and_eq_true] at harch
                      obtain ⟨rfl, rfl, hvOp, _, _⟩ := isCCRegMarker_eval hrel harch.1.1.1 (Or.inl ⟨rfl, rfl⟩) hevOp
                      obtain ⟨rfl, rfl, _, hvD1, _⟩ := isCCRegMarker_eval hrel harch.1.1.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hevD1
                      obtain ⟨rfl, rfl, _, _, hvD2⟩ := isCCRegMarker_eval hrel harch.1.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hevD2
                      obtain ⟨rfl, rfl, _, _, _⟩ := isCCRegMarker_eval hrel harch.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hevNd
                      have hvOp' : vOp = g.ccOp := hvOp rfl
                      have hvD1' : vD1 = g.ccDep1 := hvD1 rfl
                      have hvD2' : vD2 = g.ccDep2 := hvD2 rfl
                      subst hvOp'; subst hvD1'; subst hvD2'
                      have hflArch : Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 =
                          .ok ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩ := by
                        have hp := hrel.pendingRel
                        unfold PendingCC.isEmpty at hpemp
                        cases ho : e.pending.op <;> cases hd1 : e.pending.dep1 <;> cases hd2 : e.pending.dep2 <;>
                          simp [ho, hd1, hd2] at hpemp hp
                        exact hp
                      simp only [Vex.evalCCall, hflArch, Except.bind, bind, pure, Except.pure] at hev
                      cases hcd : Vex.evalCondCode cond ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩ with
                      | error _ => simp [hcd] at hev
                      | ok b =>
                        simp only [hcd, Except.ok.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨sc1, ops1, ho1, ht1, hp1, hrun1, hext1, hsz1, hb1, hrd1⟩ :=
                          emitArchCond_sim hrel.nextU_mod hrel.tempsBound
                            ⟨hrel.cf_lt, hrel.pf_lt, hrel.zf_lt, hrel.sf_lt, hrel.of_lt⟩ hcd hac
                        exact ⟨rfl, rfl, Nat.lt_of_lt_of_le (boolNat_lt2 b) (by decide),
                          sc1, ops1, 8, rfl, ho1, ht1, hp1, hrun1, hext1, hsz1, hb1,
                          hrd1, hrel.extend hext1 ht1 hp1⟩
                  · simp [hpemp, throw, throwThe, MonadExceptOf.throw] at hlo
                · simp only [harch, Bool.false_eq_true, ↓reduceIte] at hlo
                  cases hopc : isConstVal opE 64 with
                  | none => simp [hopc, throw, throwThe, MonadExceptOf.throw] at hlo
                  | some opCode =>
                    simp only [hopc] at hlo
                    obtain ⟨hopEq, hopLt⟩ := isConstVal_some hopc
                    by_cases hnd : isCCRegMarker e Vex.offCCNdep .ccNdepReg ndE = true
                    · simp only [hnd, ↓reduceIte] at hlo
                      cases hd1 : lowerExprL e d1E with
                      | error _ => simp [hd1] at hlo
                      | ok rd1 =>
                        rcases rd1 with ⟨w1, u1, e1⟩
                        simp only [hd1] at hlo
                        by_cases hw1 : (w1 == 64) = true
                        · have hw1' : w1 = 64 := by simpa using hw1
                          subst hw1'
                          simp only [hw1, ↓reduceIte] at hlo
                          cases hd2 : lowerExprL e1 d2E with
                          | error _ => simp [hd2] at hlo
                          | ok rd2 =>
                            rcases rd2 with ⟨w2, u2, e2⟩
                            simp only [hd2] at hlo
                            by_cases hw2 : (w2 == 64) = true
                            · have hw2' : w2 = 64 := by simpa using hw2
                              subst hw2'
                              simp only [hw2, ↓reduceIte] at hlo
                              cases hlc : e2.emitLazyCond cond opCode u1 u2 with
                              | error _ => simp [hlc] at hlo
                              | ok rlc =>
                                rcases rlc with ⟨u8, e3⟩
                                simp only [hlc, Except.ok.injEq, Prod.mk.injEq] at hlo
                                rcases hlo with ⟨rfl, rfl, rfl⟩
                                rw [hopEq] at hevOp
                                simp only [Vex.evalExpr, hvw64, hopLt, ↓reduceIte] at hevOp
                                obtain ⟨hwOpEq, hvOpEq, hs1Eq⟩ : 64 = wOp ∧ opCode = vOp ∧ s0 = s1 := by
                                  cases hevOp; exact ⟨rfl, rfl, rfl⟩
                                subst wOp; subst vOp; subst s1
                                obtain ⟨rfl, rfl, hvD1, sc1, ops1, b1, hbb1, ho1, ht1, hp1, hrun1, hext1, hsz1, hb1, hrd1, hrel1⟩ :=
                                  lowerExprL_sim d1E hrel hd1 hevD1
                                cases hbb1
                                obtain ⟨rfl, rfl, hvD2, sc2, ops2, b2, hbb2, ho2, ht2, hp2, hrun2, hext2, hsz2, hb2, hrd2, hrel2⟩ :=
                                  lowerExprL_sim d2E hrel1 hd2 hevD2
                                cases hbb2
                                obtain ⟨rfl, rfl, _, _, _⟩ := isCCRegMarker_eval hrel hnd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hevNd
                                simp only [Vex.evalCCall, Except.bind, bind, pure, Except.pure] at hev
                                cases hfl : Vex.evalFlags opCode vD1 vD2 with
                                | error _ => simp [hfl] at hev
                                | ok fl =>
                                  simp only [hfl] at hev
                                  cases hcd : Vex.evalCondCode cond fl with
                                  | error _ => simp [hcd] at hev
                                  | ok b =>
                                    simp only [hcd, Except.ok.injEq, Prod.mk.injEq] at hev
                                    rcases hev with ⟨rfl, rfl, rfl⟩
                                    have hrd1_2 : sc2.read u1 = .ok vD1 := (hext2.readOld u1 hb1).trans hrd1
                                    obtain ⟨sc3, ops3, ho3, ht3, hp3, hrun3, hext3, hsz3, hb3, hrd3⟩ :=
                                      emitLazyCond_sim hext2.mod8 hext2.tempsBound hsz1 hsz2
                                        (vnBound_mono hext2.le hb1) hb2 hrd1_2 hrd2 hvD1 hvD2 hfl hcd hlc
                                    have hextAll := hext1.trans (hext2.trans hext3)
                                    have htAll := ht3.trans (ht2.trans ht1)
                                    have hpAll := hp3.trans (hp2.trans hp1)
                                    exact ⟨rfl, rfl, Nat.lt_of_lt_of_le (boolNat_lt2 b) (by decide),
                                      sc3, ops1 ++ ops2 ++ ops3, 8, rfl,
                                      by rw [ho3, ho2, ho1]; simp [List.append_assoc],
                                      htAll, hpAll,
                                      by rw [runPureOps_append (by rw [runPureOps_append hrun1, hrun2]), hrun3],
                                      hextAll, hsz3, hb3, hrd3, hrel.extend hextAll htAll hpAll⟩
                            · simp [hw2, throw, throwThe, MonadExceptOf.throw] at hlo
                        · simp [hw1, throw, throwThe, MonadExceptOf.throw] at hlo
                    · simp [hnd, throw, throwThe, MonadExceptOf.throw] at hlo
    · simp [hcal, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hlo
  | .ccall _ _ [] | .ccall _ _ [_] | .ccall _ _ [_, _] | .ccall _ _ [_, _, _]
  | .ccall _ _ [_, _, _, _] | .ccall _ _ (_ :: _ :: _ :: _ :: _ :: _ :: _) =>
    simp [lowerExprL, throw, throwThe, MonadExceptOf.throw] at hlo
    split at hlo <;> cases hlo
  | .«opaque» _ _ =>
    cases hlo
  | .op name args =>
    simp only [lowerExprL] at hlo
    match args with
    | [a] =>
      simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
      cases hevA : Vex.evalExpr .regOnly {} g env s0 a with
      | error _ => simp [hevA] at hev
      | ok pA =>
        rcases pA with ⟨wa', va, s1⟩
        simp only [hevA] at hev
        cases hop : Vex.evalOp name [(wa', va)] with
        | error _ => simp [hop] at hev
        | ok pR =>
          rcases pR with ⟨wr, vr⟩
          simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          exact lowerOpL_1arg_sim hrel hlo hevA hop (fun ha => lowerExprL_sim a hrel ha hevA)
    | [a, b] =>
      simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
      cases hevA : Vex.evalExpr .regOnly {} g env s0 a with
      | error _ => simp [hevA] at hev
      | ok pA =>
        rcases pA with ⟨wa', va, s1⟩
        simp only [hevA] at hev
        cases hevB : Vex.evalExpr .regOnly {} g env s1 b with
        | error _ => simp [hevB] at hev
        | ok pB =>
          rcases pB with ⟨wb', vb, s2⟩
          simp only [hevB] at hev
          cases hop : Vex.evalOp name [(wa', va), (wb', vb)] with
          | error _ => simp [hop] at hev
          | ok pR =>
            rcases pR with ⟨wr, vr⟩
            simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            exact lowerOpL_2arg_sim hrel hlo hevA hevB hop
              (fun ha => lowerExprL_sim a hrel ha hevA)
              (fun hrel1 hb => lowerExprL_sim b hrel1 hb hevB)
    | [] =>
      simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
      cases hop : Vex.evalOp name [] with
      | error _ => simp [hop] at hev
      | ok _ => cases hop
    | a :: b :: c :: rest =>
      simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
      cases h1 : Vex.evalExpr .regOnly {} g env s0 a with
      | error _ => simp [h1] at hev
      | ok p1 =>
        rcases p1 with ⟨w1, v1, s1⟩; simp only [h1] at hev
        cases h2 : Vex.evalExpr .regOnly {} g env s1 b with
        | error _ => simp [h2] at hev
        | ok p2 =>
          rcases p2 with ⟨w2, v2, s2⟩; simp only [h2] at hev
          cases h3 : Vex.evalExpr .regOnly {} g env s2 c with
          | error _ => simp [h3] at hev
          | ok p3 =>
            rcases p3 with ⟨w3, v3, s3⟩; simp only [h3] at hev
            cases h4 : Vex.evalExprList .regOnly {} g env s3 rest with
            | error _ => simp [h4] at hev
            | ok p4 =>
              rcases p4 with ⟨vs, s4⟩; simp only [h4] at hev
              cases hop : Vex.evalOp name ((w1, v1) :: (w2, v2) :: (w3, v3) :: vs) with
              | error _ => simp [hop] at hev
              | ok _ =>
                unfold Vex.evalOp at hop
                split at hop <;> first | cases hop | (rename_i heq; cases heq)
termination_by exprDepth expr
decreasing_by all_goals (simp only [exprDepth, exprDepth.exprListDepth]; omega)

/-! ## General simulation of `lowerStmtsL`, `vexBlockToGhidraLength`, and `vexToGhidraLength` -/

private theorem no_load_ram_in_ops {ops : List Op}
    (h : ∀ op ∈ ops, match op with | .LOAD_RAM _ _ => False | _ => True) :
    ops ≠ ghidraLengthRetOps := by
  intro heq
  rw [heq] at h
  exact h (.LOAD_RAM .RIP .RSP) (by simp [ghidraLengthRetOps])

private theorem pure_ops_no_load {ops : List Op} {s s' : Scratch}
    (h : runPureOps ops s = .ok s') :
    ∀ o ∈ ops, match o with | .LOAD_RAM _ _ => False | _ => True := by
  induction ops generalizing s with
  | nil => intro o hm; cases hm
  | cons op rest ih =>
    intro o hm
    cases op with
    | unary uop dst a =>
      simp only [runPureOps, Except.bind, bind] at h
      by_cases hw : uop.widths dst.size a.size = true
      · simp only [hw, ↓reduceIte] at h
        cases hr : s.read a with
        | error _ => simp [hr] at h
        | ok va =>
          simp only [hr] at h
          cases hwr : s.write dst (uop.eval a.size va) with
          | error _ => simp [hwr] at h
          | ok s1 =>
            simp only [hwr] at h
            rcases List.mem_cons.mp hm with rfl | htl
            · trivial
            · exact ih h o htl
      · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
    | binary bop dst a b =>
      simp only [runPureOps, Except.bind, bind] at h
      by_cases hw : bop.widths dst.size a.size b.size = true
      · simp only [hw, ↓reduceIte] at h
        cases hra : s.read a with
        | error _ => simp [hra] at h
        | ok va =>
          simp only [hra] at h
          cases hrb : s.read b with
          | error _ => simp [hrb] at h
          | ok vb =>
            simp only [hrb] at h
            cases hwr : s.write dst (bop.eval a.size va vb) with
            | error _ => simp [hwr] at h
            | ok s1 =>
              simp only [hwr] at h
              rcases List.mem_cons.mp hm with rfl | htl
              · trivial
              · exact ih h o htl
      · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
    | CBRANCH _ _ | LOAD_RAM _ _ | RETURN _ => cases h

private theorem evalFlags_of_pending_empty {e : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Scratch}
    (hrel : VexEmitLRel e g env sc) (hpemp : e.pending.isEmpty = true) :
    Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 =
      .ok ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩ := by
  have hp := hrel.pendingRel
  unfold PendingCC.isEmpty at hpemp
  cases ho : e.pending.op <;> cases hd1 : e.pending.dep1 <;> cases hd2 : e.pending.dep2 <;>
    simp [ho, hd1, hd2] at hpemp hp
  exact hp

private theorem vexEmitLRel_to_guestRel {e : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Scratch}
    (hrel : VexEmitLRel e g env sc) (hpemp : e.pending.isEmpty = true) :
    LengthGuestRel sc.regs g :=
  ⟨hrel.rdi_eq.symm, hrel.rax_eq.symm, hrel.rdi_eq ▸ hrel.rdi_lt, hrel.rax_eq ▸ hrel.rax_lt,
    hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
    evalFlags_of_pending_empty hrel hpemp⟩

private theorem pending_nonempty_no_cc_marker {e : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Scratch}
    (hrel : VexEmitLRel e g env sc) (hne : e.pending.isEmpty = false) (id : Nat) :
    match e.tmps.find? (·.1 == id) with
    | some (_, .ccOpReg) | some (_, .ccDep1Reg) | some (_, .ccDep2Reg) => False
    | _ => True := by
  have ht := hrel.tmpsRel id
  cases hf : e.tmps.find? (·.1 == id) with
  | none => trivial
  | some p =>
    rcases p with ⟨k, tb⟩
    rw [hf] at ht
    cases tb with
    | ccOpReg | ccDep1Reg | ccDep2Reg => rw [hne] at ht; exact Bool.false_ne_true ht.1
    | val _ _ _ | ccNdepReg | staleCCReg => trivial

private theorem tmps_find_none_of_rel {e : EmitL} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Scratch}
    (hrel : VexEmitLRel e g env sc) (id : Nat)
    (hnone : (e.tmps.find? (·.1 == id)).isSome = false) :
    (env.find? (·.1 == id)).isSome = false := by
  have ht := hrel.tmpsRel id
  cases hf : e.tmps.find? (·.1 == id) with
  | none => rw [hf] at ht; exact ht
  | some _ => simp [hf] at hnone

@[expose] def StmtSimPost (e e' : EmitL) (blockEnd nextTarget : Nat) (sc : Scratch) (s0 : State)
    (res : (Vex.Guest × Vex.TempEnv × State) ⊕ Vex.Flow) : Prop :=
  ∃ ops pc' r',
    e'.ops = e.ops ++ ops ∧
    (∀ o ∈ ops, match o with | .LOAD_RAM _ _ => False | _ => True) ∧
    executeOps blockEnd ops sc = .ok (.next pc' r') ∧
    match res with
    | .inl (gf, envf, sf) =>
      sf = s0 ∧ pc' = nextTarget ∧ LengthGuestRel r' gf ∧
      (∀ id, (e'.tmps.find? (·.1 == id)).isSome = false → (envf.find? (·.1 == id)).isSome = false)
    | .inr (.next vpc gf sf) =>
      sf = s0 ∧ pc' = vpc ∧ LengthGuestRel r' gf
    | .inr (.done _ _) => False

theorem lowerStmtsL_sim {types : List Nat} {blockEnd nextTarget : Nat}
    {stmts : List Vex.Raw.Stmt} {e e' : EmitL}
    {g : Vex.Guest} {env : Vex.TempEnv} {sc : Scratch} {s0 : State}
    {res : (Vex.Guest × Vex.TempEnv × State) ⊕ Vex.Flow}
    (hrel : VexEmitLRel e g env sc)
    (hlo : lowerStmtsL types blockEnd nextTarget stmts e = .ok e')
    (hex : Vex.execStmts .regOnly {} types stmts g env s0 = .ok res) :
    StmtSimPost e e' blockEnd nextTarget sc s0 res := by
  induction stmts generalizing e g env sc with
  | nil =>
    simp only [lowerStmtsL, Except.bind, bind] at hlo
    by_cases hpemp : e.pending.isEmpty = true
    · simp only [hpemp, ↓reduceIte] at hlo
      by_cases hnt : (nextTarget == blockEnd) = true
      · have hnt' : nextTarget = blockEnd := by simpa using hnt
        subst nextTarget
        simp only [hnt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hlo
        subst hlo
        cases hex
        exact ⟨[], blockEnd, sc.regs, by simp, (fun _ hm => by cases hm), rfl,
          rfl, rfl, vexEmitLRel_to_guestRel hrel hpemp, fun id h => tmps_find_none_of_rel hrel id h⟩
      · simp [hnt, throw, throwThe, MonadExceptOf.throw] at hlo
    · simp [hpemp, throw, throwThe, MonadExceptOf.throw] at hlo
  | cons st rest ih =>
    cases st with
    | mark addr len delta =>
      simp only [lowerStmtsL] at hlo
      simp only [Vex.execStmts, Except.bind, bind] at hex
      by_cases hbad : (delta != 0 || len == 0 || len > 15 || addr + len ≥ Vex.bitMod 64) = true
      · simp [hbad, throw, throwThe, MonadExceptOf.throw] at hex
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hex
        exact ih hrel hlo hex
    | wrTmp id expr =>
      simp only [lowerStmtsL, Except.bind, bind] at hlo
      simp only [Vex.execStmts, Except.bind, bind] at hex
      cases ht : types[id]? with
      | none => simp [ht, throw, throwThe, MonadExceptOf.throw] at hlo
      | some declW =>
        simp only [ht] at hlo hex
        by_cases hwv : Vex.validWidth declW = true
        · simp only [hwv, ↓reduceIte] at hlo hex
          by_cases hredef : (e.tmps.find? (·.1 == id)).isSome = true
          · simp [hredef, throw, throwThe, MonadExceptOf.throw] at hlo
          simp only [hredef, Bool.false_eq_true, ↓reduceIte] at hlo
          have hredefEnv : (env.find? (·.1 == id)).isSome = false :=
            tmps_find_none_of_rel hrel id (Bool.eq_false_iff.mpr hredef)
          simp only [hredefEnv, Bool.false_eq_true, ↓reduceIte] at hex
          -- Helper for the standard value-binding branch of wrTmp
          have hStd :
              (do
                let bound := provedUpperBound e.tmps expr
                let (w, v, e1) ← lowerExprL e expr
                unless w == declW do throw (BridgeError.typeMismatch declW w)
                let bytes ← bitsToBytes w
                let (u, e2) := e1.freshU bytes
                let offU := match u with | .u o _ => o | _ => 0
                lowerStmtsL types blockEnd nextTarget rest
                  { (e2.addOp (.unary .COPY u v)) with tmps := (id, .val w offU bound) :: e2.tmps }) = .ok e' →
              StmtSimPost e e' blockEnd nextTarget sc s0 res := by
            intro hdo
            simp only [Except.bind, bind] at hdo
            cases hx : lowerExprL e expr with
            | error _ => simp [hx] at hdo
            | ok rx =>
              rcases rx with ⟨w, vn, e1⟩
              simp only [hx] at hdo
              by_cases hwd : (w == declW) = true
              · have hwd' : w = declW := by simpa using hwd
                subst declW
                simp only [hwd, ↓reduceIte] at hdo
                cases hbb : bitsToBytes w with
                | error _ => simp [hbb] at hdo
                | ok bytes =>
                  simp only [hbb] at hdo
                  cases hev : Vex.evalExpr .regOnly {} g env s0 expr with
                  | error _ => simp [hev] at hex
                  | ok pev =>
                    rcases pev with ⟨w', v, s1⟩
                    simp only [hev] at hex
                    obtain ⟨hw'Eq, hs1Eq, hvlt, sc1, ops1, b1, hbb1, ho1, ht1, hp1, hrun1, hext1, hsz1, _, hrd1, hrel1⟩ :=
                      lowerExprL_sim expr hrel hx hev
                    subst w'; subst s1
                    rw [hbb] at hbb1; cases hbb1
                    simp only [beq_self_eq_true, ↓reduceIte] at hex
                    have ⟨hby, _⟩ := bitsToBytes_valid hbb
                    let sc2 : Scratch := { sc1 with temps := (e1.nextU, bytes, v) :: sc1.temps }
                    have he2 := scratchExt_alloc hext1.mod8 hext1.tempsBound bytes v
                    have hrun2 : runPureOps [.unary .COPY (.u e1.nextU bytes) vn] sc1 = .ok sc2 := by
                      rw [runPureOps_unary .COPY v hrd1 (scratch_write_u hext1.mod8 hby)
                        (by rw [hsz1]; simp [Unary.widths, Varnode.size]) rfl]
                      rfl
                    let e2 : EmitL := { ((e1.freshU bytes).2.addOp (.unary .COPY (.u e1.nextU bytes) vn)) with
                      tmps := (id, .val w e1.nextU (provedUpperBound e.tmps expr)) :: e1.tmps }
                    have hrel2 : VexEmitLRel e2 g ((id, w, v) :: env) sc2 := by
                      have hbase := hrel1.extend (e' := (e1.freshU bytes).2.addOp (.unary .COPY (.u e1.nextU bytes) vn)) he2 rfl rfl
                      refine ⟨hbase.nextU_mod, hbase.tempsBound, hbase.rdi_eq, hbase.rax_eq,
                        hbase.rdi_lt, hbase.rax_lt, hbase.cf_lt, hbase.of_lt, hbase.sf_lt,
                        hbase.pf_lt, hbase.zf_lt, hbase.ccBounds, hbase.pendingRel, ?_⟩
                      intro k
                      dsimp only [e2]
                      rw [List.find?_cons]
                      by_cases hkid : id = k
                      · subst hkid
                        simp only [beq_self_eq_true]
                        exact ⟨v, bytes, hbb, lookupTemp_cons_eq, hvlt,
                          (fun kb hkb => provedUpperBound_sound expr hrel hkb hev),
                          by dsimp [EmitL.freshU, EmitL.addOp]; omega, scratch_read_u_eq⟩
                      · simp only [beq_false_of_ne hkid]
                        have htk := hbase.tmpsRel k
                        dsimp only [EmitL.freshU, EmitL.addOp] at htk
                        cases hf : e1.tmps.find? (·.1 == k) with
                        | none =>
                          rw [hf] at htk; simp only [List.find?_cons, beq_false_of_ne hkid]; exact htk
                        | some p =>
                          rcases p with ⟨_, tb⟩
                          rw [hf] at htk
                          cases tb with
                          | val tw toff bnd =>
                            obtain ⟨tv, tb', hbb', hlu', hlt', hbd', hoff', hrd'⟩ := htk
                            exact ⟨tv, tb', hbb', (lookupTemp_cons_ne hkid).trans hlu', hlt', hbd', hoff', hrd'⟩
                          | ccOpReg | ccDep1Reg | ccDep2Reg =>
                            exact ⟨htk.1, (lookupTemp_cons_ne hkid).trans htk.2⟩
                          | ccNdepReg =>
                            obtain ⟨tv, hlu'⟩ := htk; exact ⟨tv, (lookupTemp_cons_ne hkid).trans hlu'⟩
                          | staleCCReg =>
                            obtain ⟨tw, tv, hlu'⟩ := htk; exact ⟨tw, tv, (lookupTemp_cons_ne hkid).trans hlu'⟩
                    obtain ⟨opsR, pc', r', hoR, hnlR, hexR, hpost⟩ := @ih e2 _ _ _ hrel2 hdo hex
                    have hrun12 : runPureOps (ops1 ++ [.unary .COPY (.u e1.nextU bytes) vn]) sc = .ok sc2 := by
                      rw [runPureOps_append hrun1, hrun2]
                    refine ⟨(ops1 ++ [.unary .COPY (.u e1.nextU bytes) vn]) ++ opsR, pc', r',
                      by rw [hoR]; dsimp [e2, EmitL.freshU, EmitL.addOp]; rw [ho1]; simp [List.append_assoc],
                      fun o hm => by
                        rcases List.mem_append.mp hm with hm12 | hmR
                        · exact pure_ops_no_load hrun12 o hm12
                        · exact hnlR o hmR,
                      by rw [executeOps_pure_append hrun12, hexR], hpost⟩
              · simp [hwd, throw, throwThe, MonadExceptOf.throw] at hdo
          -- Helper for CC register marker binding
          have hCCMark : ∀ (off : Nat) (mk : TmpBinding) (v : Nat),
              expr = .get off 64 → declW = 64 → g.read off 64 = .ok v →
              (mk = .ccOpReg ∨ mk = .ccDep1Reg ∨ mk = .ccDep2Reg ∨ mk = .ccNdepReg) →
              (mk = .ccOpReg → e.pending.isEmpty = true ∧ v = g.ccOp) →
              (mk = .ccDep1Reg → e.pending.isEmpty = true ∧ v = g.ccDep1) →
              (mk = .ccDep2Reg → e.pending.isEmpty = true ∧ v = g.ccDep2) →
              lowerStmtsL types blockEnd nextTarget rest { e with tmps := (id, mk) :: e.tmps } = .ok e' →
              StmtSimPost e e' blockEnd nextTarget sc s0 res := by
            intro off mk v hexpr hdw hrd hmk h1 h2 h3 hrest
            subst hexpr; subst hdw
            simp only [Vex.evalExpr, hrd, Except.bind, bind, pure, Except.pure, beq_self_eq_true, ↓reduceIte] at hex
            have hrel' : VexEmitLRel { e with tmps := (id, mk) :: e.tmps } g ((id, 64, v) :: env) sc := by
              refine ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rax_eq,
                hrel.rdi_lt, hrel.rax_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt,
                hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.pendingRel, ?_⟩
              intro k
              dsimp only
              rw [List.find?_cons]
              by_cases hkid : id = k
              · subst hkid
                simp only [beq_self_eq_true]
                rcases hmk with rfl | rfl | rfl | rfl
                · obtain ⟨hp, rfl⟩ := h1 rfl; exact ⟨hp, lookupTemp_cons_eq⟩
                · obtain ⟨hp, rfl⟩ := h2 rfl; exact ⟨hp, lookupTemp_cons_eq⟩
                · obtain ⟨hp, rfl⟩ := h3 rfl; exact ⟨hp, lookupTemp_cons_eq⟩
                · exact ⟨v, lookupTemp_cons_eq⟩
              · simp only [beq_false_of_ne hkid]
                have htk := hrel.tmpsRel k
                cases hf : e.tmps.find? (·.1 == k) with
                | none => rw [hf] at htk; simp only [List.find?_cons, beq_false_of_ne hkid]; exact htk
                | some p =>
                  rcases p with ⟨_, tb⟩; rw [hf] at htk
                  cases tb with
                  | val tw toff bnd =>
                    obtain ⟨tv, tb', hbb', hlu', hlt', hbd', hoff', hrd'⟩ := htk
                    exact ⟨tv, tb', hbb', (lookupTemp_cons_ne hkid).trans hlu', hlt', hbd', hoff', hrd'⟩
                  | ccOpReg | ccDep1Reg | ccDep2Reg =>
                    exact ⟨htk.1, (lookupTemp_cons_ne hkid).trans htk.2⟩
                  | ccNdepReg =>
                    obtain ⟨tv, hlu'⟩ := htk; exact ⟨tv, (lookupTemp_cons_ne hkid).trans hlu'⟩
                  | staleCCReg =>
                    obtain ⟨tw, tv, hlu'⟩ := htk; exact ⟨tw, tv, (lookupTemp_cons_ne hkid).trans hlu'⟩
            exact @ih { e with tmps := (id, mk) :: e.tmps } _ _ _ hrel' hrest hex
          -- Dispatch on `expr`
          cases expr with
          | get off gw =>
            by_cases h64 : gw = 64
            · subst h64
              by_cases hc1 : (off == Vex.offCCOp) = true
              · have hc1' : off = Vex.offCCOp := by simpa using hc1
                subst hc1'; simp only [hc1, ↓reduceIte] at hlo
                by_cases hd64 : (declW == 64) = true
                · have hd64' : declW = 64 := by simpa using hd64
                  subst hd64'; simp only [hd64, ↓reduceIte] at hlo
                  by_cases hp : e.pending.isEmpty = true
                  · simp only [hp, ↓reduceIte] at hlo
                    exact hCCMark Vex.offCCOp .ccOpReg g.ccOp rfl rfl rfl (Or.inl rfl)
                      (fun _ => ⟨hp, rfl⟩) (fun h => by cases h) (fun h => by cases h) hlo
                  · simp [hp, throw, throwThe, MonadExceptOf.throw] at hlo
                · simp [hd64, throw, throwThe, MonadExceptOf.throw] at hlo
              simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hlo
              by_cases hc2 : (off == Vex.offCCDep1) = true
              · have hc2' : off = Vex.offCCDep1 := by simpa using hc2
                subst hc2'; simp only [hc2, ↓reduceIte] at hlo
                by_cases hd64 : (declW == 64) = true
                · have hd64' : declW = 64 := by simpa using hd64
                  subst hd64'; simp only [hd64, ↓reduceIte] at hlo
                  by_cases hp : e.pending.isEmpty = true
                  · simp only [hp, ↓reduceIte] at hlo
                    exact hCCMark Vex.offCCDep1 .ccDep1Reg g.ccDep1 rfl rfl rfl (Or.inr (Or.inl rfl))
                      (fun h => by cases h) (fun _ => ⟨hp, rfl⟩) (fun h => by cases h) hlo
                  · simp [hp, throw, throwThe, MonadExceptOf.throw] at hlo
                · simp [hd64, throw, throwThe, MonadExceptOf.throw] at hlo
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hlo
              by_cases hc3 : (off == Vex.offCCDep2) = true
              · have hc3' : off = Vex.offCCDep2 := by simpa using hc3
                subst hc3'; simp only [hc3, ↓reduceIte] at hlo
                by_cases hd64 : (declW == 64) = true
                · have hd64' : declW = 64 := by simpa using hd64
                  subst hd64'; simp only [hd64, ↓reduceIte] at hlo
                  by_cases hp : e.pending.isEmpty = true
                  · simp only [hp, ↓reduceIte] at hlo
                    exact hCCMark Vex.offCCDep2 .ccDep2Reg g.ccDep2 rfl rfl rfl (Or.inr (Or.inr (Or.inl rfl)))
                      (fun h => by cases h) (fun h => by cases h) (fun _ => ⟨hp, rfl⟩) hlo
                  · simp [hp, throw, throwThe, MonadExceptOf.throw] at hlo
                · simp [hd64, throw, throwThe, MonadExceptOf.throw] at hlo
              simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hlo
              by_cases hc4 : (off == Vex.offCCNdep) = true
              · have hc4' : off = Vex.offCCNdep := by simpa using hc4
                subst hc4'; simp only [hc4, ↓reduceIte] at hlo
                by_cases hd64 : (declW == 64) = true
                · have hd64' : declW = 64 := by simpa using hd64
                  subst hd64'; simp only [hd64, ↓reduceIte] at hlo
                  exact hCCMark Vex.offCCNdep .ccNdepReg g.ccNdep rfl rfl rfl (Or.inr (Or.inr (Or.inr rfl)))
                    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hlo
                · simp [hd64, throw, throwThe, MonadExceptOf.throw] at hlo
              simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hlo
              exact hStd hlo
            · cases gw with
              | zero => exact hStd hlo
              | succ gn =>
                exact hStd (by
                  split at hlo
                  · rename_i heq; cases heq; omega
                  · exact hlo)
          | _ => exact hStd hlo
        · simp [hwv, throw, throwThe, MonadExceptOf.throw] at hlo
    | put off expr =>
      simp only [lowerStmtsL, Except.bind, bind] at hlo
      simp only [Vex.execStmts, Except.bind, bind] at hex
      by_cases hrip : (off == Vex.offRIP) = true
      · have hrip' : off = Vex.offRIP := by simpa using hrip
        subst hrip'
        simp only [beq_self_eq_true, ↓reduceIte] at hlo hex
        cases hic : isConstVal expr 64 with
        | none => simp [hic, throw, throwThe, MonadExceptOf.throw] at hlo
        | some pcVal =>
          simp only [hic] at hlo
          obtain ⟨rfl, hpcLt⟩ := isConstVal_some hic
          simp only [hpcLt, ↓reduceIte] at hex
          have hrel' : VexEmitLRel e { g with rip := pcVal } env sc :=
            ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rax_eq, hrel.rdi_lt, hrel.rax_lt,
              hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds,
              hrel.pendingRel, hrel.tmpsRel⟩
          exact ih hrel' hlo hex
      simp only [hrip, Bool.false_eq_true, ↓reduceIte] at hlo hex
      by_cases hrsp : (off == Vex.offRSP) = true
      · simp [hrsp, throw, throwThe, MonadExceptOf.throw] at hlo
      simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hlo
      by_cases hccop : (off == Vex.offCCOp) = true
      · have hccop' : off = Vex.offCCOp := by simpa using hccop
        subst hccop'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
        by_cases hpemp : e.pending.isEmpty = true
        · simp only [hpemp, ↓reduceIte] at hlo
          cases hic : isConstVal expr 64 with
          | none => simp [hic, throw, throwThe, MonadExceptOf.throw] at hlo
          | some opCode =>
            simp only [hic] at hlo
            by_cases hopOk : (opCode == Vex.ccOpCopy || opCode == Vex.ccOpShrQ) = true
            · simp only [hopOk, ↓reduceIte] at hlo
              obtain ⟨rfl, hopLt⟩ := isConstVal_some hic
              simp only [Vex.evalExpr, Vex.validWidth, hopLt, ↓reduceIte,
                Vex.Guest.write, Vex.offCCOp, Vex.offRIP, Vex.offRAX, Vex.offRCX, Vex.offRDX,
                Vex.offRSP, Vex.offRSI, Vex.offRDI, Vex.offR8, Vex.offR9] at hex
              have hopDisj : opCode = Vex.ccOpCopy ∨ opCode = Vex.ccOpShrQ := by
                simpa [Bool.or_eq_true, beq_iff_eq] using hopOk
              have hrel' : VexEmitLRel { e with tmps := invalidateCCMarkers e.tmps, pending := { op := some opCode } }
                  { g with ccOp := opCode } env sc := by
                refine ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rax_eq,
                  hrel.rdi_lt, hrel.rax_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt,
                  hrel.pf_lt, hrel.zf_lt, ⟨hopLt, hrel.ccBounds.2.1, hrel.ccBounds.2.2.1, hrel.ccBounds.2.2.2⟩,
                  ⟨rfl, hopDisj⟩, ?_⟩
                intro k
                dsimp only
                rw [invalidateCCMarkers_find?]
                have htk := hrel.tmpsRel k
                cases hf : e.tmps.find? (·.1 == k) with
                | none => rw [hf] at htk; exact htk
                | some p =>
                  rcases p with ⟨_, tb⟩; rw [hf] at htk
                  cases tb with
                  | ccOpReg | ccDep1Reg | ccDep2Reg => exact ⟨64, _, htk.2⟩
                  | val _ _ _ | ccNdepReg | staleCCReg => exact htk
              exact @ih { e with tmps := invalidateCCMarkers e.tmps, pending := { op := some opCode } } _ _ _ hrel' hlo hex
            · simp [hopOk, throw, throwThe, MonadExceptOf.throw] at hlo
        · simp [hpemp, throw, throwThe, MonadExceptOf.throw] at hlo
      simp only [hccop, Bool.false_eq_true, ↓reduceIte] at hlo
      by_cases hccd1 : (off == Vex.offCCDep1) = true
      · have hccd1' : off = Vex.offCCDep1 := by simpa using hccd1
        subst hccd1'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
        cases hop : e.pending.op with
        | none => simp [hop, throw, throwThe, MonadExceptOf.throw] at hlo
        | some opCode =>
          simp only [hop] at hlo
          cases hd1p : e.pending.dep1 with
          | some _ => simp [hd1p, throw, throwThe, MonadExceptOf.throw] at hlo
          | none =>
            simp only [hd1p, Option.isNone_none, ↓reduceIte] at hlo
            have hd2p : e.pending.dep2 = none := by
              have hp := hrel.pendingRel
              cases hd2 : e.pending.dep2 with
              | none => rfl
              | some _ => simp [hop, hd1p, hd2] at hp
            have hpendG : g.ccOp = opCode ∧ (opCode = Vex.ccOpCopy ∨ opCode = Vex.ccOpShrQ) := by
              have hp := hrel.pendingRel; simp [hop, hd1p, hd2p] at hp; exact hp
            cases hx : lowerExprL e expr with
            | error _ => simp [hx] at hlo
            | ok rx =>
              rcases rx with ⟨w, vn, e1⟩
              simp only [hx] at hlo
              by_cases hw64 : (w == 64) = true
              · have hw64' : w = 64 := by simpa using hw64
                subst hw64'; simp only [hw64, ↓reduceIte] at hlo
                cases hev : Vex.evalExpr .regOnly {} g env s0 expr with
                | error _ => simp [hev] at hex
                | ok pev =>
                  rcases pev with ⟨w', v, s1⟩
                  simp only [hev] at hex
                  obtain ⟨rfl, rfl, hvlt, sc1, ops1, b1, hbb1, ho1, ht1, hp1, hrun1, hext1, hsz1, _, hrd1, hrel1⟩ :=
                    lowerExprL_sim expr hrel hx hev
                  cases hbb1
                  simp only [Vex.Guest.write, Vex.offCCDep1, Vex.offCCOp, Vex.offRIP, Vex.offRAX,
                    Vex.offRCX, Vex.offRDX, Vex.offRSP, Vex.offRSI, Vex.offRDI, Vex.offR8, Vex.offR9] at hex
                  let sc2 : Scratch := { sc1 with temps := (e1.nextU, 8, v) :: sc1.temps }
                  have he2 := scratchExt_alloc hext1.mod8 hext1.tempsBound 8 v
                  have hrun2 : runPureOps [.unary .COPY (.u e1.nextU 8) vn] sc1 = .ok sc2 := by
                    rw [runPureOps_unary .COPY v hrd1 (scratch_write_u hext1.mod8 (Or.inr (Or.inr rfl))) (by rw [hsz1]; rfl) rfl]
                    rfl
                  let e2 : EmitL := EmitL.addOp { e1 with nextU := e1.nextU + 8 } (.unary .COPY (.u e1.nextU 8) vn)
                  have he2_nextU : e2.nextU = e1.nextU + 8 := rfl
                  have he2_tmps : e2.tmps = e.tmps := ht1
                  have hne_pend : e.pending.isEmpty = false := by simp [PendingCC.isEmpty, hop]
                  by_cases hcopy : (opCode == Vex.ccOpCopy) = true
                  · have hcopy' : opCode = Vex.ccOpCopy := by simpa using hcopy
                    subst hcopy'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
                    dsimp only [EmitL.freshU] at hlo
                    change (match e2.commitFlags Vex.ccOpCopy (.u e1.nextU 8) none with
                      | Except.error err => Except.error err
                      | Except.ok v => lowerStmtsL types blockEnd nextTarget rest v) = .ok e' at hlo
                    cases hcm : e2.commitFlags Vex.ccOpCopy (.u e1.nextU 8) none with
                    | error _ => rw [hcm] at hlo; cases hlo
                    | ok e3 =>
                      rw [hcm] at hlo
                      obtain ⟨sc3, ops3, fl, ho3, ht3, hp3, hle3, hmod3, hrun3, hrdi3, hrax3,
                        hcf3, hpf3, hzf3, hsf3, hof3, htb3, hold3, hevFl, hflEq⟩ :=
                        commitFlags_sim (d2 := g.ccDep2) he2.mod8 he2.tempsBound rfl
                          (fun _ _ h => by cases h; omega)
                          scratch_read_u_eq hvlt (fun _ h => by cases h) hcm
                      have hrel3 : VexEmitLRel e3 { g with ccDep1 := v } env sc3 := by
                        refine ⟨hmod3, htb3, hrdi3.trans ((hext1.trans he2).regsEq ▸ hrel.rdi_eq),
                          hrax3.trans ((hext1.trans he2).regsEq ▸ hrel.rax_eq),
                          hrel.rdi_lt, hrel.rax_lt, hcf3, hof3, hsf3, hpf3, hzf3,
                          ⟨hrel.ccBounds.1, hvlt, hrel.ccBounds.2.2.1, hrel.ccBounds.2.2.2⟩, ?_, ?_⟩
                        · simp only [hp3]
                          rw [hpendG.1, ← hflEq]; exact hevFl
                        · intro k
                          rw [ht3, he2_tmps]
                          have hnoCC := pending_nonempty_no_cc_marker hrel hne_pend k
                          have htk := hrel.tmpsRel k
                          cases hf : e.tmps.find? (·.1 == k) with
                          | none => rw [hf] at htk; exact htk
                          | some p =>
                            rcases p with ⟨_, tb⟩; rw [hf] at htk hnoCC
                            cases tb with
                            | val tw toff bnd =>
                              obtain ⟨tv, tb', hbb', hlu', hlt', hbd', hoff', hrd'⟩ := htk
                              have hlt2 : toff < e2.nextU := by have := (hext1.trans he2).le; omega
                              exact ⟨tv, tb', hbb', hlu', hlt', hbd', Nat.lt_of_lt_of_le hlt2 hle3,
                                (hold3 toff tb' hlt2).trans (((hext1.trans he2).readOld (.u toff tb')
                                  (fun _ _ h => by cases h; exact hoff')).trans hrd')⟩
                            | ccOpReg | ccDep1Reg | ccDep2Reg => exact False.elim hnoCC
                            | ccNdepReg | staleCCReg => exact htk
                      obtain ⟨opsR, pc', r', hoR, hnlR, hexR, hpost⟩ := @ih e3 _ _ _ hrel3 hlo hex
                      have hrun123 : runPureOps (ops1 ++ [.unary .COPY (.u e1.nextU 8) vn] ++ ops3) sc = .ok sc3 := by
                        rw [runPureOps_append (by rw [runPureOps_append hrun1, hrun2]), hrun3]
                      refine ⟨(ops1 ++ [.unary .COPY (.u e1.nextU 8) vn] ++ ops3) ++ opsR, pc', r',
                        by rw [hoR, ho3]; dsimp [e2, EmitL.addOp]; rw [ho1]; simp [List.append_assoc],
                        fun o hm => by
                          rcases List.mem_append.mp hm with hm1 | hmR
                          · exact pure_ops_no_load hrun123 o hm1
                          · exact hnlR o hmR,
                        by rw [executeOps_pure_append hrun123, hexR], hpost⟩
                  · simp only [hcopy, Bool.false_eq_true, ↓reduceIte] at hlo
                    have hshr : opCode = Vex.ccOpShrQ := by
                      rcases hpendG.2 with rfl | h
                      · simp at hcopy
                      · exact h
                    let e3 : EmitL := { e2 with pending := { e1.pending with dep1 := some e1.nextU } }
                    have hrel3 : VexEmitLRel e3 { g with ccDep1 := v } env sc2 := by
                      have he12 := hext1.trans he2
                      refine ⟨he12.mod8, he12.tempsBound, he12.regsEq ▸ hrel.rdi_eq, he12.regsEq ▸ hrel.rax_eq,
                        hrel.rdi_lt, hrel.rax_lt, he12.regsEq ▸ hrel.cf_lt, he12.regsEq ▸ hrel.of_lt,
                        he12.regsEq ▸ hrel.sf_lt, he12.regsEq ▸ hrel.pf_lt, he12.regsEq ▸ hrel.zf_lt,
                        ⟨hrel.ccBounds.1, hvlt, hrel.ccBounds.2.2.1, hrel.ccBounds.2.2.2⟩, ?_, ?_⟩
                      · dsimp only [e3]; rw [hp1, hop, hd2p]
                        exact ⟨hpendG.1, hshr, by dsimp [e2, EmitL.addOp]; omega,
                          scratch_read_u_eq, hvlt⟩
                      · intro k
                        dsimp only [e3]; rw [he2_tmps]
                        have hnoCC := pending_nonempty_no_cc_marker hrel hne_pend k
                        have htk := hrel.tmpsRel k
                        cases hf : e.tmps.find? (·.1 == k) with
                        | none => rw [hf] at htk; exact htk
                        | some p =>
                          rcases p with ⟨_, tb⟩; rw [hf] at htk hnoCC
                          cases tb with
                          | val tw toff bnd =>
                            obtain ⟨tv, tb', hbb', hlu', hlt', hbd', hoff', hrd'⟩ := htk
                            exact ⟨tv, tb', hbb', hlu', hlt', hbd', Nat.lt_of_lt_of_le hoff' he12.le,
                              (he12.readOld (.u toff tb') (fun _ _ h => by cases h; exact hoff')).trans hrd'⟩
                          | ccOpReg | ccDep1Reg | ccDep2Reg => exact False.elim hnoCC
                          | ccNdepReg | staleCCReg => exact htk
                    obtain ⟨opsR, pc', r', hoR, hnlR, hexR, hpost⟩ := @ih e3 _ _ _ hrel3 hlo hex
                    have hrun12 : runPureOps (ops1 ++ [.unary .COPY (.u e1.nextU 8) vn]) sc = .ok sc2 := by
                      rw [runPureOps_append hrun1, hrun2]
                    refine ⟨(ops1 ++ [.unary .COPY (.u e1.nextU 8) vn]) ++ opsR, pc', r',
                      by rw [hoR]; dsimp [e3, e2, EmitL.freshU, EmitL.addOp]; rw [ho1]; simp [List.append_assoc],
                      fun o hm => by
                        rcases List.mem_append.mp hm with hm1 | hmR
                        · exact pure_ops_no_load hrun12 o hm1
                        · exact hnlR o hmR,
                      by rw [executeOps_pure_append hrun12, hexR], hpost⟩
              · simp [hw64, throw, throwThe, MonadExceptOf.throw] at hlo
      simp only [hccd1, Bool.false_eq_true, ↓reduceIte] at hlo
      by_cases hccd2 : (off == Vex.offCCDep2) = true
      · have hccd2' : off = Vex.offCCDep2 := by simpa using hccd2
        subst hccd2'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
        cases hop : e.pending.op with
        | none => simp [hop, throw, throwThe, MonadExceptOf.throw] at hlo
        | some opCode =>
          simp only [hop] at hlo
          cases hd1p : e.pending.dep1 with
          | none => simp [hd1p, throw, throwThe, MonadExceptOf.throw] at hlo
          | some off1 =>
            simp only [hd1p] at hlo
            cases hd2p : e.pending.dep2 with
            | some _ => simp [hd2p, throw, throwThe, MonadExceptOf.throw] at hlo
            | none =>
              simp only [hd2p, Option.isNone_none, ↓reduceIte] at hlo
              have hpendG : g.ccOp = opCode ∧ opCode = Vex.ccOpShrQ ∧ off1 < e.nextU ∧
                  sc.read (.u off1 8) = .ok g.ccDep1 ∧ g.ccDep1 < Vex.bitMod 64 := by
                have hp := hrel.pendingRel; simp [hop, hd1p, hd2p] at hp; exact hp
              cases hx : lowerExprL e expr with
              | error _ => simp [hx] at hlo
              | ok rx =>
                rcases rx with ⟨w, vn, e1⟩
                simp only [hx] at hlo
                by_cases hw64 : (w == 64) = true
                · have hw64' : w = 64 := by simpa using hw64
                  subst hw64'; simp only [hw64, ↓reduceIte] at hlo
                  cases hev : Vex.evalExpr .regOnly {} g env s0 expr with
                  | error _ => simp [hev] at hex
                  | ok pev =>
                    rcases pev with ⟨w', v, s1⟩
                    simp only [hev] at hex
                    obtain ⟨rfl, rfl, hvlt, sc1, ops1, b1, hbb1, ho1, ht1, hp1, hrun1, hext1, hsz1, _, hrd1, hrel1⟩ :=
                      lowerExprL_sim expr hrel hx hev
                    cases hbb1
                    simp only [Vex.Guest.write, Vex.offCCDep2, Vex.offCCDep1, Vex.offCCOp,
                      Vex.offRIP, Vex.offRAX, Vex.offRCX, Vex.offRDX, Vex.offRSP, Vex.offRSI,
                      Vex.offRDI, Vex.offR8, Vex.offR9] at hex
                    let sc2 : Scratch := { sc1 with temps := (e1.nextU, 8, v) :: sc1.temps }
                    have he2 := scratchExt_alloc hext1.mod8 hext1.tempsBound 8 v
                    have hrun2 : runPureOps [.unary .COPY (.u e1.nextU 8) vn] sc1 = .ok sc2 := by
                      rw [runPureOps_unary .COPY v hrd1 (scratch_write_u hext1.mod8 (Or.inr (Or.inr rfl))) (by rw [hsz1]; rfl) rfl]
                      rfl
                    let e2 : EmitL := EmitL.addOp { e1 with nextU := e1.nextU + 8 } (.unary .COPY (.u e1.nextU 8) vn)
                    dsimp only [EmitL.freshU] at hlo
                    split at hlo
                    · cases hlo
                    · rename_i e3 hcm
                      have hcm' : e2.commitFlags opCode (.u off1 8) (some (.u e1.nextU 8)) = .ok e3 := hcm
                      have he12 := hext1.trans he2
                      have hrd_d1 : sc2.read (.u off1 8) = .ok g.ccDep1 :=
                        (he12.readOld (.u off1 8) (fun _ _ h => by cases h; exact hpendG.2.2.1)).trans hpendG.2.2.2.1
                      obtain ⟨sc3, ops3, fl, ho3, ht3, hp3, hle3, hmod3, hrun3, hrdi3, hrax3,
                        hcf3, hpf3, hzf3, hsf3, hof3, htb3, hold3, hevFl, hflEq⟩ :=
                        commitFlags_sim (d1 := g.ccDep1) (d2 := v) he2.mod8 he2.tempsBound rfl
                          (fun _ _ h => by cases h; exact Nat.lt_of_lt_of_le hpendG.2.2.1 he12.le)
                          hrd_d1 hpendG.2.2.2.2
                          (fun u2 hu2 => by
                            cases hu2
                            exact ⟨rfl, fun _ _ h => by cases h; have : e2.nextU = e1.nextU + 8 := rfl; omega,
                              scratch_read_u_eq, hvlt⟩) hcm'
                      have hne_pend : e.pending.isEmpty = false := by simp [PendingCC.isEmpty, hop]
                      have hrel3 : VexEmitLRel e3 { g with ccDep2 := v } env sc3 := by
                        refine ⟨hmod3, htb3, hrdi3.trans (he12.regsEq ▸ hrel.rdi_eq),
                          hrax3.trans (he12.regsEq ▸ hrel.rax_eq),
                          hrel.rdi_lt, hrel.rax_lt, hcf3, hof3, hsf3, hpf3, hzf3,
                          ⟨hrel.ccBounds.1, hrel.ccBounds.2.1, hvlt, hrel.ccBounds.2.2.2⟩, ?_, ?_⟩
                        · simp only [hp3]
                          rw [hpendG.1, ← hflEq]; exact hevFl
                        · intro k
                          rw [ht3]; change _
                          have he2t : e2.tmps = e.tmps := ht1
                          rw [he2t]
                          have hnoCC := pending_nonempty_no_cc_marker hrel hne_pend k
                          have htk := hrel.tmpsRel k
                          cases hf : e.tmps.find? (·.1 == k) with
                          | none => rw [hf] at htk; exact htk
                          | some p =>
                            rcases p with ⟨_, tb⟩; rw [hf] at htk hnoCC
                            cases tb with
                            | val tw toff bnd =>
                              obtain ⟨tv, tb', hbb', hlu', hlt', hbd', hoff', hrd'⟩ := htk
                              have hlt2 : toff < e2.nextU := Nat.lt_of_lt_of_le hoff' he12.le
                              exact ⟨tv, tb', hbb', hlu', hlt', hbd', Nat.lt_of_lt_of_le hlt2 hle3,
                                (hold3 toff tb' hlt2).trans ((he12.readOld (.u toff tb')
                                  (fun _ _ h => by cases h; exact hoff')).trans hrd')⟩
                            | ccOpReg | ccDep1Reg | ccDep2Reg => exact False.elim hnoCC
                            | ccNdepReg | staleCCReg => exact htk
                      obtain ⟨opsR, pc', r', hoR, hnlR, hexR, hpost⟩ := @ih e3 _ _ _ hrel3 hlo hex
                      have hrun123 : runPureOps (ops1 ++ [.unary .COPY (.u e1.nextU 8) vn] ++ ops3) sc = .ok sc3 := by
                        rw [runPureOps_append (by rw [runPureOps_append hrun1, hrun2]), hrun3]
                      refine ⟨(ops1 ++ [.unary .COPY (.u e1.nextU 8) vn] ++ ops3) ++ opsR, pc', r',
                        by rw [hoR, ho3]; dsimp [e2, EmitL.addOp]; rw [ho1]; simp [List.append_assoc],
                        fun o hm => by
                          rcases List.mem_append.mp hm with hm1 | hmR
                          · exact pure_ops_no_load hrun123 o hm1
                          · exact hnlR o hmR,
                        by rw [executeOps_pure_append hrun123, hexR], hpost⟩
                · simp [hw64, throw, throwThe, MonadExceptOf.throw] at hlo
      simp only [hccd2, Bool.false_eq_true, ↓reduceIte] at hlo
      by_cases hrdi : (off == Vex.offRDI) = true
      · have hrdi' : off = Vex.offRDI := by simpa using hrdi
        subst hrdi'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
        cases hx : lowerExprL e expr with
        | error _ => simp [hx] at hlo
        | ok rx =>
          rcases rx with ⟨w, vn, e1⟩
          simp only [hx] at hlo
          by_cases hw64 : (w == 64) = true
          · have hw64' : w = 64 := by simpa using hw64
            subst hw64'; simp only [hw64, ↓reduceIte] at hlo
            cases hev : Vex.evalExpr .regOnly {} g env s0 expr with
            | error _ => simp [hev] at hex
            | ok pev =>
              rcases pev with ⟨w', v, s1⟩
              simp only [hev] at hex
              obtain ⟨rfl, rfl, hvlt, sc1, ops1, b1, hbb1, ho1, ht1, hp1, hrun1, hext1, hsz1, _, hrd1, hrel1⟩ :=
                lowerExprL_sim expr hrel hx hev
              cases hbb1
              simp only [Vex.Guest.write, Vex.offRDI, Vex.offRIP, Vex.offRAX, Vex.offRCX,
                Vex.offRDX, Vex.offRSP, Vex.offRSI] at hex
              let sc2 : Scratch := { sc1 with regs.rdi := v }
              have hrun2 : runPureOps [.unary .COPY .RDI vn] sc1 = .ok sc2 := by
                rw [runPureOps_unary .COPY v (dst := .RDI) hrd1 rfl (by rw [hsz1]; rfl) rfl]; rfl
              have hrel2 : VexEmitLRel (e1.addOp (.unary .COPY .RDI vn)) { g with rdi := v } env sc2 := by
                refine ⟨hrel1.nextU_mod, hrel1.tempsBound, rfl, hrel1.rax_eq, hvlt, hrel1.rax_lt,
                  hrel1.cf_lt, hrel1.of_lt, hrel1.sf_lt, hrel1.pf_lt, hrel1.zf_lt, hrel1.ccBounds,
                  hrel1.pendingRel, hrel1.tmpsRel⟩
              obtain ⟨opsR, pc', r', hoR, hnlR, hexR, hpost⟩ := @ih (e1.addOp (.unary .COPY .RDI vn)) _ _ _ hrel2 hlo hex
              have hrun12 : runPureOps (ops1 ++ [.unary .COPY .RDI vn]) sc = .ok sc2 := by
                rw [runPureOps_append hrun1, hrun2]
              refine ⟨(ops1 ++ [.unary .COPY .RDI vn]) ++ opsR, pc', r',
                by rw [hoR]; dsimp [EmitL.addOp]; rw [ho1]; simp [List.append_assoc],
                fun o hm => by
                  rcases List.mem_append.mp hm with hm1 | hmR
                  · exact pure_ops_no_load hrun12 o hm1
                  · exact hnlR o hmR,
                by rw [executeOps_pure_append hrun12, hexR], hpost⟩
          · simp [hw64, throw, throwThe, MonadExceptOf.throw] at hlo
      simp only [hrdi, Bool.false_eq_true, ↓reduceIte] at hlo
      by_cases hrax : (off == Vex.offRAX) = true
      · have hrax' : off = Vex.offRAX := by simpa using hrax
        subst hrax'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
        cases hx : lowerExprL e expr with
        | error _ => simp [hx] at hlo
        | ok rx =>
          rcases rx with ⟨w, vn, e1⟩
          simp only [hx] at hlo
          by_cases hw64 : (w == 64) = true
          · have hw64' : w = 64 := by simpa using hw64
            subst hw64'; simp only [hw64, ↓reduceIte] at hlo
            cases hev : Vex.evalExpr .regOnly {} g env s0 expr with
            | error _ => simp [hev] at hex
            | ok pev =>
              rcases pev with ⟨w', v, s1⟩
              simp only [hev] at hex
              obtain ⟨rfl, rfl, hvlt, sc1, ops1, b1, hbb1, ho1, ht1, hp1, hrun1, hext1, hsz1, _, hrd1, hrel1⟩ :=
                lowerExprL_sim expr hrel hx hev
              cases hbb1
              simp only [Vex.Guest.write, Vex.offRAX, Vex.offRIP] at hex
              let sc2 : Scratch := { sc1 with regs.rax := v }
              have hrun2 : runPureOps [.unary .COPY .RAX vn] sc1 = .ok sc2 := by
                rw [runPureOps_unary .COPY v (dst := .RAX) hrd1 rfl (by rw [hsz1]; rfl) rfl]; rfl
              have hrel2 : VexEmitLRel (e1.addOp (.unary .COPY .RAX vn)) { g with rax := v } env sc2 := by
                refine ⟨hrel1.nextU_mod, hrel1.tempsBound, hrel1.rdi_eq, rfl, hrel1.rdi_lt, hvlt,
                  hrel1.cf_lt, hrel1.of_lt, hrel1.sf_lt, hrel1.pf_lt, hrel1.zf_lt, hrel1.ccBounds,
                  hrel1.pendingRel, hrel1.tmpsRel⟩
              obtain ⟨opsR, pc', r', hoR, hnlR, hexR, hpost⟩ := @ih (e1.addOp (.unary .COPY .RAX vn)) _ _ _ hrel2 hlo hex
              have hrun12 : runPureOps (ops1 ++ [.unary .COPY .RAX vn]) sc = .ok sc2 := by
                rw [runPureOps_append hrun1, hrun2]
              refine ⟨(ops1 ++ [.unary .COPY .RAX vn]) ++ opsR, pc', r',
                by rw [hoR]; dsimp [EmitL.addOp]; rw [ho1]; simp [List.append_assoc],
                fun o hm => by
                  rcases List.mem_append.mp hm with hm1 | hmR
                  · exact pure_ops_no_load hrun12 o hm1
                  · exact hnlR o hmR,
                by rw [executeOps_pure_append hrun12, hexR], hpost⟩
          · simp [hw64, throw, throwThe, MonadExceptOf.throw] at hlo
      simp [hrax, throw, throwThe, MonadExceptOf.throw] at hlo
    | store _ _ _ => simp only [lowerStmtsL] at hlo; split at hlo <;> cases hlo
    | exit guardExpr taken jk ipOff =>
      cases rest with
      | cons _ _ => simp [lowerStmtsL] at hlo
      | nil =>
        simp only [lowerStmtsL, Except.bind, bind] at hlo
        simp only [Vex.execStmts, Except.bind, bind] at hex
        by_cases hjk : (jk == "Ijk_Boring" && ipOff == Vex.offRIP) = true
        · simp only [hjk, ↓reduceIte] at hlo hex
          by_cases htk : taken < Vex.bitMod 64
          · simp only [htk, ↓reduceIte] at hlo hex
            by_cases hpemp : e.pending.isEmpty = true
            · simp only [hpemp, ↓reduceIte] at hlo
              cases hx : lowerExprL e guardExpr with
              | error _ => simp [hx] at hlo
              | ok rx =>
                rcases rx with ⟨gw, gV, e1⟩
                simp only [hx] at hlo
                by_cases hgw : (gw == 1) = true
                · have hgw1 : gw = 1 := by simpa using hgw
                  subst hgw1; simp only [hgw, ↓reduceIte] at hlo
                  cases hev : Vex.evalExpr .regOnly {} g env s0 guardExpr with
                  | error _ => simp [hev] at hex
                  | ok pev =>
                    rcases pev with ⟨gw', gv, s1⟩
                    simp only [hev] at hex
                    obtain ⟨rfl, rfl, hgv, sc1, ops1, b1, hbb1, ho1, ht1, hp1, hrun1, hext1, hsz1, _, hrd1, hrel1⟩ :=
                      lowerExprL_sim guardExpr hrel hx hev
                    cases hbb1
                    simp only [beq_self_eq_true, ↓reduceIte] at hex
                    have hrelG : LengthGuestRel sc1.regs g :=
                      vexEmitLRel_to_guestRel hrel1 (by rw [hp1]; exact hpemp)
                    by_cases hnt : (nextTarget == blockEnd) = true
                    · have hnt' : nextTarget = blockEnd := by simpa using hnt
                      subst nextTarget
                      simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hlo
                      subst hlo
                      have hexOps : executeOps blockEnd (ops1 ++ [.CBRANCH taken gV]) sc =
                          .ok (.next (if gv = 0 then blockEnd else taken) sc1.regs) := by
                        rw [executeOps_pure_append hrun1]
                        simp [executeOps, hsz1, hrd1, Functor.map, Except.map]
                      refine ⟨ops1 ++ [.CBRANCH taken gV], if gv = 0 then blockEnd else taken, sc1.regs,
                        by dsimp [EmitL.addOp]; rw [ho1, List.append_assoc],
                        fun o hm => by
                          rcases List.mem_append.mp hm with hm1 | hm2
                          · exact pure_ops_no_load hrun1 o hm1
                          · simp only [List.mem_singleton] at hm2; subst hm2; trivial,
                        hexOps, ?_⟩
                      by_cases hgv1 : gv = 1
                      · subst hgv1; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hex
                        subst hex
                        exact ⟨rfl, by simp, hrelG.withRip taken⟩
                      · have hgv0 : gv = 0 := by unfold Vex.bitMod at hgv; omega
                        subst hgv0; simp only [show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hex
                        subst hex
                        exact ⟨rfl, by simp, hrelG, fun k hk => tmps_find_none_of_rel hrel1 k hk⟩
                    · simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hlo
                      by_cases htkEnd : (taken == blockEnd) = true
                      · have htkEnd' : taken = blockEnd := by simpa using htkEnd
                        subst taken
                        simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hlo
                        subst hlo
                        let sc2 : Scratch := { sc1 with temps := (e1.nextU, 1, gv ^^^ 1) :: sc1.temps }
                        have hrunNeg : runPureOps [.unary .BOOL_NEGATE (.u e1.nextU 1) gV] sc1 = .ok sc2 := by
                          rw [runPureOps_unary .BOOL_NEGATE (gv ^^^ 1) hrd1
                            (scratch_write_u hext1.mod8 (Or.inl rfl)) (by rw [hsz1]; rfl) rfl]
                          rfl
                        have hrun12 : runPureOps (ops1 ++ [.unary .BOOL_NEGATE (.u e1.nextU 1) gV]) sc = .ok sc2 := by
                          rw [runPureOps_append hrun1, hrunNeg]
                        have hexOps : executeOps blockEnd
                            (ops1 ++ [.unary .BOOL_NEGATE (.u e1.nextU 1) gV, .CBRANCH nextTarget (.u e1.nextU 1)]) sc =
                            .ok (.next (if gv ^^^ 1 = 0 then blockEnd else nextTarget) sc1.regs) := by
                          have hsplit : ops1 ++ [.unary .BOOL_NEGATE (.u e1.nextU 1) gV, .CBRANCH nextTarget (.u e1.nextU 1)] =
                              (ops1 ++ [.unary .BOOL_NEGATE (.u e1.nextU 1) gV]) ++ [.CBRANCH nextTarget (.u e1.nextU 1)] := by
                            simp [List.append_assoc]
                          rw [hsplit, executeOps_pure_append hrun12]
                          simp [executeOps, sc2, scratch_read_u_eq, Varnode.size, Functor.map, Except.map]
                        refine ⟨ops1 ++ [.unary .BOOL_NEGATE (.u e1.nextU 1) gV, .CBRANCH nextTarget (.u e1.nextU 1)],
                          if gv ^^^ 1 = 0 then blockEnd else nextTarget, sc1.regs,
                          by dsimp [EmitL.freshU, EmitL.addOps]; rw [ho1, List.append_assoc],
                          fun o hm => by
                            rcases List.mem_append.mp hm with hm1 | hm2
                            · exact pure_ops_no_load hrun1 o hm1
                            · rcases List.mem_cons.mp hm2 with rfl | hm3
                              · trivial
                              · rcases List.mem_singleton.mp hm3 with rfl; trivial,
                          hexOps, ?_⟩
                        by_cases hgv1 : gv = 1
                        · subst hgv1; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hex
                          subst hex
                          exact ⟨rfl, by simp, hrelG.withRip blockEnd⟩
                        · have hgv0 : gv = 0 := by unfold Vex.bitMod at hgv; omega
                          subst hgv0; simp only [show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hex
                          subst hex
                          exact ⟨rfl, by simp, hrelG, fun k hk => tmps_find_none_of_rel hrel1 k hk⟩
                      · simp [htkEnd, throw, throwThe, MonadExceptOf.throw] at hlo
                · simp [hgw, throw, throwThe, MonadExceptOf.throw] at hlo
            · simp [hpemp, throw, throwThe, MonadExceptOf.throw] at hlo
          · simp [htk, throw, throwThe, MonadExceptOf.throw] at hlo
        · simp [hjk, throw, throwThe, MonadExceptOf.throw] at hlo
    | abiHint _ _ _ | «opaque» _ _ => simp [lowerStmtsL] at hlo

/-- Initial `VexEmitLRel` at block entry from `LengthGuestRel`. -/
theorem vexEmitLRel_init {r : Regs} {g : Vex.Guest} (h : LengthGuestRel r g) :
    VexEmitLRel {} g [] ⟨r, []⟩ :=
  ⟨by decide, (fun _ _ _ hm => by cases hm), h.rdi_eq.symm, h.rax_eq.symm,
    h.rdi_eq ▸ h.rdi_lt, h.rax_eq ▸ h.rax_lt, h.cf_lt, h.of_lt, h.sf_lt, h.pf_lt, h.zf_lt,
    h.ccBounds, h.flags_ok, fun _ => rfl⟩

@[expose] def BlockSimPost (b : Vex.Raw.Block) (instrs : List Instr) (r : Regs)
    (s0 : State) (flow : Vex.Flow) : Prop :=
  match flow with
  | .next pc' g' s' =>
    s' = s0 ∧
    ∃ i ∈ instrs, i.pc = b.address ∧ ∃ r', i.step r = .ok (.next pc' r') ∧ LengthGuestRel r' g'
  | .done g' s' =>
    s' = s0 ∧
    ((∃ i ∈ instrs, i.pc = b.address ∧ ∃ r', i.step r = .ok (.done r') ∧ LengthGuestRel r' g') ∨
     (∃ i1 ∈ instrs, ∃ i2 ∈ instrs, ∃ pcMid rMid r',
       i1.pc = b.address ∧ i2.pc = pcMid ∧
       i1.step r = .ok (.next pcMid rMid) ∧ i2.step rMid = .ok (.done r') ∧
       LengthGuestRel r' g'))

theorem vexBlockToGhidraLengthPacket_sim {b : Vex.Raw.Block} {pkt : LengthBlockPacket}
    {r : Regs} {g : Vex.Guest} {s0 : State} {flow : Vex.Flow}
    (hrel : LengthGuestRel r g)
    (htr : vexBlockToGhidraLengthPacket b = .ok pkt)
    (hex : Vex.execBlock .regOnly {} b g s0 = .ok flow) :
    BlockSimPost b pkt.instrs r s0 flow := by
  unfold vexBlockToGhidraLengthPacket at htr
  unfold Vex.execBlock at hex
  simp only [Except.bind, bind] at htr hex
  by_cases hip : (b.ipOffset == Vex.offRIP) = true
  · simp only [hip, ↓reduceIte] at htr hex
    cases hcm : checkFlatVexBlock b with
    | error _ => simp [hcm] at htr
    | ok mkPair =>
      rcases mkPair with ⟨allMarks, totalLen⟩
      simp only [hcm] at htr
      by_cases hret : (b.jumpKind == "Ijk_Ret") = true
      · simp only [hret, ↓reduceIte] at htr hex
        cases hsp : Vex.splitRetSuffix b.statements with
        | mk body mrs =>
          cases mrs with
          | none => simp [hsp, throw, throwThe, MonadExceptOf.throw] at htr
          | some rs =>
            simp only [hsp] at htr hex
            cases hnxt : b.next with
            | const _ _ | get _ _ | op _ _ | load _ _ _ | ite _ _ _ | ccall _ _ _ | «opaque» _ _ =>
              simp [hnxt, throw, throwThe, MonadExceptOf.throw] at htr
            | tmp nextId =>
              simp only [hnxt] at htr hex
              by_cases hnid : (nextId == rs.tRet) = true
              · simp only [hnid, ↓reduceIte] at htr hex
                split at htr
                · cases htr
                · cases hbody : body with
                  | nil =>
                    rw [hbody] at htr hex
                    simp only [List.isEmpty_nil, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at htr
                    subst htr
                    simp only [Vex.execStmts] at hex
                    cases hct : Vex.checkRetTemps b.types [] rs with
                    | error _ => simp [hct] at hex
                    | ok _ =>
                      simp only [hct, pure, Except.pure, Except.ok.injEq] at hex
                      subst hex
                      exact ⟨rfl, Or.inl ⟨⟨b.address, rs.retLen, ghidraLengthRetOps⟩, by simp, rfl, r, rfl, hrel⟩⟩
                  | cons st rest =>
                    rw [hbody] at htr hex
                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at htr
                    cases hbm : checkMarksStrict b.address (st :: rest) with
                    | error _ => simp [hbm] at htr
                    | ok bmPair =>
                      rcases bmPair with ⟨bodyMarks, bodyLen⟩
                      simp only [hbm] at htr
                      by_cases hcont : (b.address + bodyLen == rs.retPc) = true
                      · have hcont' : b.address + bodyLen = rs.retPc := by simpa using hcont
                        simp only [hcont, ↓reduceIte] at htr
                        cases hlo : lowerStmtsL b.types rs.retPc rs.retPc (st :: rest) {} with
                        | error _ => simp [hlo] at htr
                        | ok e' =>
                          simp only [hlo] at htr
                          split at htr
                          · cases htr
                          · simp only [pure, Except.pure, Except.ok.injEq] at htr
                            subst htr
                            cases hexB : Vex.execStmts .regOnly {} b.types (st :: rest) g [] s0 with
                            | error _ => simp [hexB] at hex
                            | ok rB =>
                              simp only [hexB] at hex
                              obtain ⟨ops, pc', r', ho, hnl, hexOps, hpost⟩ :=
                                lowerStmtsL_sim (vexEmitLRel_init hrel) hlo hexB
                              have ho' : e'.ops = ops := by simpa using ho
                              have hneRet : e'.ops ≠ ghidraLengthRetOps := by
                                rw [ho']; exact no_load_ram_in_ops hnl
                              have hstep1 : Instr.step ⟨b.address, bodyLen, e'.ops⟩ r = .ok (.next pc' r') := by
                                unfold Instr.step
                                split
                                · rename_i heq; exact False.elim (hneRet heq)
                                · rw [hcont', ho']; exact hexOps
                              cases rB with
                              | inr fl =>
                                simp only [Except.ok.injEq] at hex; subst hex
                                cases fl with
                                | done _ _ => exact False.elim hpost
                                | next vpc gf sf =>
                                  obtain ⟨rfl, rfl, hrel'⟩ := hpost
                                  exact ⟨rfl, ⟨b.address, bodyLen, e'.ops⟩, by simp, rfl, r', hstep1, hrel'⟩
                              | inl stB =>
                                rcases stB with ⟨gf, envf, sf⟩
                                cases hct : Vex.checkRetTemps b.types envf rs with
                                | error _ => simp [hct] at hex
                                | ok _ =>
                                  simp only [hct, pure, Except.pure, Except.ok.injEq] at hex
                                  subst hex
                                  obtain ⟨rfl, rfl, hrel', _⟩ := hpost
                                  exact ⟨rfl, Or.inr ⟨⟨b.address, bodyLen, e'.ops⟩, by simp,
                                    ⟨rs.retPc, rs.retLen, ghidraLengthRetOps⟩, by simp,
                                    rs.retPc, r', r', rfl, rfl, hstep1, rfl, hrel'⟩⟩
                      · simp [hcont, throw, throwThe, MonadExceptOf.throw] at htr
              · simp [hnid, throw, throwThe, MonadExceptOf.throw] at htr
      simp only [hret, Bool.false_eq_true, ↓reduceIte] at htr hex
      by_cases hbor : (b.jumpKind == "Ijk_Boring") = true
      · simp only [hbor, ↓reduceIte] at htr hex
        cases hic : isConstVal b.next 64 with
        | none => simp [hic, throw, throwThe, MonadExceptOf.throw] at htr
        | some nextTarget =>
          simp only [hic] at htr
          obtain ⟨hnxtEq, hntLt⟩ := isConstVal_some hic
          simp only [hnxtEq, hntLt, ↓reduceIte] at hex
          cases hlo : lowerStmtsL b.types (b.address + totalLen) nextTarget b.statements {} with
          | error _ => simp [hlo] at htr
          | ok e' =>
            simp only [hlo, pure, Except.pure, Except.ok.injEq] at htr
            subst htr
            cases hexB : Vex.execStmts .regOnly {} b.types b.statements g [] s0 with
            | error _ => simp [hexB] at hex
            | ok rB =>
              simp only [hexB] at hex
              obtain ⟨ops, pc', r', ho, hnl, hexOps, hpost⟩ :=
                lowerStmtsL_sim (vexEmitLRel_init hrel) hlo hexB
              have ho' : e'.ops = ops := by simpa using ho
              have hneRet : e'.ops ≠ ghidraLengthRetOps := by
                rw [ho']; exact no_load_ram_in_ops hnl
              have hstep1 : Instr.step ⟨b.address, totalLen, e'.ops⟩ r = .ok (.next pc' r') := by
                unfold Instr.step
                split
                · rename_i heq; exact False.elim (hneRet heq)
                · rw [ho']; exact hexOps
              cases rB with
              | inr fl =>
                simp only [Except.ok.injEq] at hex; subst hex
                cases fl with
                | done _ _ => exact False.elim hpost
                | next vpc gf sf =>
                  obtain ⟨rfl, rfl, hrel'⟩ := hpost
                  exact ⟨rfl, ⟨b.address, totalLen, e'.ops⟩, by simp, rfl, r', hstep1, hrel'⟩
              | inl stB =>
                rcases stB with ⟨gf, envf, sf⟩
                simp only [Except.ok.injEq] at hex; subst hex
                obtain ⟨rfl, hpcEq, hrel', _⟩ := hpost
                rw [hpcEq] at hstep1
                exact ⟨rfl, ⟨b.address, totalLen, e'.ops⟩, by simp, rfl, r', hstep1, hrel'.withRip nextTarget⟩
      · simp [hbor, throw, throwThe, MonadExceptOf.throw] at htr
  · simp [hip, throw, throwThe, MonadExceptOf.throw] at htr

/-- General multi-step semantic preservation for `vexToGhidraLengthPackets`:
any terminating execution of an accepted VEX program in `fuel` blocks is simulated by the
translated `lengthPacketsToInstrs packets` in at most `fuel + 1` instructions (the `+ 1`
accounts for splitting a non-empty `Ijk_Ret` block into body + `RET` instruction). -/
theorem vexToGhidraLengthPackets_execute_sim {blocks : List Vex.Raw.Block}
    {packets : List LengthBlockPacket}
    (htr : vexToGhidraLengthPackets blocks = .ok packets) :
    ∀ (fuel fuelG : Nat) (pc : Nat) (r : Regs) (g : Vex.Guest) (s0 : State)
      (g' : Vex.Guest) (s' : State),
      fuel + 1 ≤ fuelG →
      LengthGuestRel r g →
      Vex.execute .regOnly blocks {} fuel pc g s0 = .ok (g', s') →
      s' = s0 ∧ ∃ r', Silmaril.Machine.Ghidra.Varint.execute (lengthPacketsToInstrs packets) fuelG pc r = .ok r' ∧ LengthGuestRel r' g' := by
  unfold vexToGhidraLengthPackets at htr
  simp only [Except.bind, bind] at htr
  by_cases hemp : blocks.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw] at htr
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at htr
  cases hdB : checkDistinctNat (blocks.map (·.address)) with
  | error _ => simp [hdB] at htr
  | ok _ =>
    simp only [hdB] at htr
    cases hmap : blocks.mapM vexBlockToGhidraLengthPacket with
    | error _ => simp [hmap] at htr
    | ok ps =>
      simp only [hmap] at htr
      cases hdF : checkDistinctNat ((lengthPacketsToInstrs ps).map (·.pc)) with
      | error _ => rw [hdF] at htr; cases htr
      | ok _ =>
        rw [hdF] at htr
        by_cases h0 : (ps.filterMap fun p => p.retMark?.map (·.pc)).contains 0 = true
        · simp only [h0, ↓reduceIte] at htr; cases htr
        simp only [h0, Bool.false_eq_true, ↓reduceIte] at htr
        cases hdisj : checkBlocksTargetsDisjoint (ps.filterMap fun p => p.retMark?.map (·.pc)) blocks with
        | error _ => rw [hdisj] at htr; cases htr
        | ok _ =>
          rw [hdisj] at htr
          simp only [pure, Except.pure, Except.ok.injEq] at htr
          subst htr
          have hBlockMem : ∀ b ∈ blocks, ∃ pkt ∈ ps, vexBlockToGhidraLengthPacket b = .ok pkt := by
            clear hdB hdF hemp h0 hdisj
            induction blocks generalizing ps with
            | nil => intro b hm; cases hm
            | cons hd tl ih =>
              simp only [List.mapM_cons, Except.bind, bind] at hmap
              cases h1 : vexBlockToGhidraLengthPacket hd with
              | error _ => simp [h1] at hmap
              | ok pkt1 =>
                simp only [h1] at hmap
                cases h2 : tl.mapM vexBlockToGhidraLengthPacket with
                | error _ => simp [h2] at hmap
                | ok rest =>
                  simp only [h2, pure, Except.pure, Except.ok.injEq] at hmap
                  subst hmap
                  intro b hm
                  rcases List.mem_cons.mp hm with rfl | htl
                  · exact ⟨pkt1, by simp, h1⟩
                  · obtain ⟨pkt, hmem, htr'⟩ := ih rest h2 b htl
                    exact ⟨pkt, by simp [hmem], htr'⟩
          intro fuel
          induction fuel with
          | zero => intro _ _ _ _ _ _ _ _ _ hex; cases hex
          | succ n ih =>
            intro fuelG pc r g s0 g' s' hle hrel hex
            simp only [Vex.execute, Except.bind, bind] at hex
            cases hf : blocks.find? (·.address == pc) with
            | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hex
            | some b =>
              simp only [hf] at hex
              have hbMem := List.mem_of_find?_eq_some hf
              have hbPc : b.address = pc := by simpa [beq_iff_eq] using List.find?_some hf
              obtain ⟨pkt, hpktMem, hpktTr⟩ := hBlockMem b hbMem
              cases hbl : Vex.execBlock .regOnly {} b g s0 with
              | error _ => simp [hbl] at hex
              | ok fl =>
                simp only [hbl] at hex
                have hsim := vexBlockToGhidraLengthPacket_sim hrel hpktTr hbl
                cases fl with
                | done gf sf =>
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hex
                  rcases hex with ⟨rfl, rfl⟩
                  obtain ⟨rfl, hcases⟩ := hsim
                  rcases hcases with ⟨i, hiMem, hiPc, r1, hstep1, hrel1⟩ | ⟨i1, hi1Mem, i2, hi2Mem, pcMid, rMid, r1, hi1Pc, hi2Pc, hstep1, hstep2, hrel1⟩
                  · obtain ⟨fg1, rfl⟩ : ∃ k, fuelG = k + 1 := ⟨fuelG - 1, by omega⟩
                    have hiFlat : i ∈ lengthPacketsToInstrs ps :=
                      List.mem_flatten.mpr ⟨pkt.instrs, List.mem_map_of_mem hpktMem, hiMem⟩
                    have hfind : (lengthPacketsToInstrs ps).find? (·.pc == pc) = some i := by
                      rw [← hbPc, ← hiPc]; exact checkDistinctNat_find? hdF hiFlat
                    exact ⟨rfl, r1, by simp only [Silmaril.Machine.Ghidra.Varint.execute, hfind, hstep1, Except.bind, bind, pure, Except.pure], hrel1⟩
                  · obtain ⟨fg2, rfl⟩ : ∃ k, fuelG = k + 2 := ⟨fuelG - 2, by omega⟩
                    have hi1Flat : i1 ∈ lengthPacketsToInstrs ps :=
                      List.mem_flatten.mpr ⟨pkt.instrs, List.mem_map_of_mem hpktMem, hi1Mem⟩
                    have hi2Flat : i2 ∈ lengthPacketsToInstrs ps :=
                      List.mem_flatten.mpr ⟨pkt.instrs, List.mem_map_of_mem hpktMem, hi2Mem⟩
                    have hfind1 : (lengthPacketsToInstrs ps).find? (·.pc == pc) = some i1 := by
                      rw [← hbPc, ← hi1Pc]; exact checkDistinctNat_find? hdF hi1Flat
                    have hfind2 : (lengthPacketsToInstrs ps).find? (·.pc == pcMid) = some i2 := by
                      rw [← hi2Pc]; exact checkDistinctNat_find? hdF hi2Flat
                    exact ⟨rfl, r1, by simp only [Silmaril.Machine.Ghidra.Varint.execute, hfind1, hstep1, hfind2, hstep2, Except.bind, bind, pure, Except.pure], hrel1⟩
                | next addr gm sm =>
                  obtain ⟨hsEq, i, hiMem, hiPc, rMid, hstep1, hrelMid⟩ := hsim
                  subst hsEq
                  obtain ⟨fg1, rfl⟩ : ∃ k, fuelG = k + 1 := ⟨fuelG - 1, by omega⟩
                  have hiFlat : i ∈ lengthPacketsToInstrs ps :=
                    List.mem_flatten.mpr ⟨pkt.instrs, List.mem_map_of_mem hpktMem, hiMem⟩
                  have hfind : (lengthPacketsToInstrs ps).find? (·.pc == pc) = some i := by
                    rw [← hbPc, ← hiPc]; exact checkDistinctNat_find? hdF hiFlat
                  obtain ⟨rfl, rFin, hexG, hrelFin⟩ := ih fg1 addr rMid gm sm g' s' (by omega) hrelMid hex
                  exact ⟨rfl, rFin, by simp only [Silmaril.Machine.Ghidra.Varint.execute, hfind, hstep1, hexG, Except.bind, bind], hrelFin⟩

/-- Run a Ghidra `Varint.Instr` program with explicit `fuel` and observe unsigned EAX + untouched caller. -/
@[expose] def runGhidraLength {σ : Type} (prog : List Instr) (fuel : Nat) (x : UInt64) (caller : σ) :
    Except Fault (UInt64 × σ) := do
  let r ← Silmaril.Machine.Ghidra.Varint.execute prog fuel 0 { rdi := x.toNat }
  return ((r.rax % modulus 4).toUInt64, caller)

/-- General preservation of `Vex.runLength` by `vexToGhidraLengthPackets` over all `x : UInt64`
and opaque caller state `σ`. -/
theorem vexToGhidraLengthPackets_preserves_ok {blocks : List Vex.Raw.Block}
    {packets : List LengthBlockPacket}
    (htr : vexToGhidraLengthPackets blocks = .ok packets)
    {σ : Type} {fuel fuelG : Nat} {x out : UInt64} {caller : σ}
    (hle : fuel + 1 ≤ fuelG)
    (hv : Vex.runLength blocks fuel x caller = .ok (out, caller)) :
    runGhidraLength (lengthPacketsToInstrs packets) fuelG x caller = .ok (out, caller) := by
  unfold Vex.runLength at hv
  simp only [Except.bind, bind] at hv
  cases hex : Vex.execute .regOnly blocks {} fuel 0 { rdi := x.toNat } {} with
  | error _ => simp [hex] at hv
  | ok p =>
    rcases p with ⟨gf, sf⟩
    simp only [hex, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, _⟩
    obtain ⟨_, r', hexG, hrel'⟩ :=
      vexToGhidraLengthPackets_execute_sim htr fuel fuelG 0 { rdi := x.toNat } { rdi := x.toNat } {} gf sf
        hle (lengthGuestRel_init x) hex
    unfold runGhidraLength
    simp only [hexG, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨by rw [hrel'.rax_eq]; rfl, trivial⟩

/-- Monotonicity of `Varint.execute` in fuel (terminating runs stay identical with more fuel). -/
theorem varint_execute_fuel_mono {instrs : List Instr} :
    ∀ {n m pc : Nat} {r r' : Regs},
      n ≤ m → Silmaril.Machine.Ghidra.Varint.execute instrs n pc r = .ok r' →
      Silmaril.Machine.Ghidra.Varint.execute instrs m pc r = .ok r' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; cases h
  | succ k ih =>
    intro m pc r r' hle hex
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Silmaril.Machine.Ghidra.Varint.execute, Except.bind, bind] at hex ⊢
    cases hf : instrs.find? (·.pc == pc) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hex
    | some i =>
      simp only [hf] at hex ⊢
      cases hs : i.step r with
      | error _ => simp [hs] at hex
      | ok fl =>
        simp only [hs] at hex ⊢
        cases fl with
        | done final => exact hex
        | next addr regs => exact ih (by omega) hex

/-- General monotonicity of `Vex.execute` in fuel. -/
theorem vex_execute_fuel_mono {mode : Vex.Mode} {blocks : List Vex.Raw.Block} {l : Layout} :
    ∀ {n m pc : Nat} {g : Vex.Guest} {s : State} {res : Vex.Guest × State},
      n ≤ m → Vex.execute mode blocks l n pc g s = .ok res →
      Vex.execute mode blocks l m pc g s = .ok res := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ k ih =>
    intro m pc g s res hle hex
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Vex.execute, Except.bind, bind] at hex ⊢
    cases hf : blocks.find? (·.address == pc) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hex
    | some b =>
      simp only [hf] at hex ⊢
      cases hs : Vex.execBlock mode l b g s with
      | error _ => simp [hs] at hex
      | ok fl =>
        simp only [hs] at hex ⊢
        cases fl with
        | done final st => exact hex
        | next addr g' st' => exact ih (by omega) hex

/-! ## Concrete verified translations, mark preservation, and both round-trips for `sqlite3VarintLen` -/

/-- Extract the exact `IMark(pc, len, 0)` sequence of a VEX block. -/
@[expose] def extractBlockMarks (b : Vex.Raw.Block) : List MarkSpan :=
  b.statements.filterMap fun st => match st with | .mark a l 0 => some ⟨a, l⟩ | _ => none

/-- The pinned real LibVEX lift (`Fixture.vexLengthBlocks`) translates cleanly into
explicit block-level `LengthBlockPacket`s preserving exact x86 `MarkSpan`s. -/
@[expose] def vexLengthFixtureAsPackets : List LengthBlockPacket :=
  match vexToGhidraLengthPackets Fixture.vexLengthBlocks with
  | .ok ps => ps
  | .error _ => []

@[expose] def vexLengthFixtureAsGhidra : List Instr :=
  lengthPacketsToInstrs vexLengthFixtureAsPackets

theorem vexLengthFixture_to_packets_ok :
    vexToGhidraLengthPackets Fixture.vexLengthBlocks = .ok vexLengthFixtureAsPackets := by
  have h : (vexToGhidraLengthPackets Fixture.vexLengthBlocks).isOk = true := by decide +kernel
  unfold vexLengthFixtureAsPackets
  cases htr : vexToGhidraLengthPackets Fixture.vexLengthBlocks with
  | error _ => rw [htr] at h; cases h
  | ok _ => rfl

/-- Concrete `V → G` exact semantic preservation over all `UInt64` and opaque caller state `σ`. -/
theorem vexLengthFixture_to_ghidra_eq {σ : Type} (x : UInt64) (caller : σ)
    {fuel : Nat} (hfuel : vexLengthBudget + 1 ≤ fuel) :
    runGhidraLength vexLengthFixtureAsGhidra fuel x caller =
      .ok (measured x, caller) := by
  have hv := vexLength_run_eq x caller vexLengthBudget (Nat.le_refl _)
  exact vexToGhidraLengthPackets_preserves_ok vexLengthFixture_to_packets_ok hfuel hv

/-- Concrete `G → V` artifact: real Ghidra single-instruction P-code (`code`) → flat VEX. -/
@[expose] def ghidraLengthFixtureAsVex : List Vex.Raw.Block :=
  match ghidraLengthToVex code with
  | .ok bs => bs
  | .error _ => []

theorem ghidraLengthFixture_to_vex_ok :
    ghidraLengthToVex code = .ok ghidraLengthFixtureAsVex := by
  have h : (ghidraLengthToVex code).isOk = true := by decide +kernel
  unfold ghidraLengthFixtureAsVex
  cases htr : ghidraLengthToVex code with
  | error _ => rw [htr] at h; cases h
  | ok _ => rfl

/-- Concrete `V → G → V` round-trip artifact: real LibVEX → block-level `LengthBlockPacket`s → flat VEX,
preserving exact original variable-length x86 `IMark` boundaries (no synthetic 15-byte chunking). -/
@[expose] def lengthRoundTripVGV : List Vex.Raw.Block :=
  match ghidraLengthPacketsToVex vexLengthFixtureAsPackets with
  | .ok bs => bs
  | .error _ => []

theorem lengthRoundTrip_VGV_ok :
    ghidraLengthPacketsToVex vexLengthFixtureAsPackets = .ok lengthRoundTripVGV := by
  have h : (ghidraLengthPacketsToVex vexLengthFixtureAsPackets).isOk = true := by decide +kernel
  unfold lengthRoundTripVGV
  cases htr : ghidraLengthPacketsToVex vexLengthFixtureAsPackets with
  | error _ => rw [htr] at h; cases h
  | ok _ => rfl

/-- Exact variable-length `IMark` preservation on `V → G → V` for `sqlite3VarintLen`! -/
theorem lengthRoundTrip_VGV_exact_marks :
    lengthRoundTripVGV.map extractBlockMarks = Fixture.vexLengthBlocks.map extractBlockMarks := by
  decide +kernel

/-- Concrete `V → G → V` round-trip equivalence over ALL `UInt64` and opaque caller state `σ`! -/
theorem lengthRoundTrip_VGV_eq {σ : Type} (x : UInt64) (caller : σ)
    {fuel : Nat} (hfuel : vexLengthBudget + 1 ≤ fuel) :
    Vex.runLength lengthRoundTripVGV fuel x caller =
      Vex.runLength Fixture.vexLengthBlocks fuel x caller := by
  have hg := vexLengthFixture_to_ghidra_eq x caller hfuel
  unfold runGhidraLength vexLengthFixtureAsGhidra at hg
  cases hexG : Silmaril.Machine.Ghidra.Varint.execute (lengthPacketsToInstrs vexLengthFixtureAsPackets) fuel 0 { rdi := x.toNat } with
  | error _ => simp [hexG, Except.bind, bind] at hg
  | ok r =>
    simp only [hexG, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
    have hvgv := ghidraLengthPacketsToVex_preserves_ok lengthRoundTrip_VGV_ok caller hexG
    rw [hg.1] at hvgv
    have hv := vexLength_run_eq x caller fuel (by omega)
    rw [hvgv, hv]

/-- Concrete `G → V → G` round-trip artifact: real Ghidra P-code → flat VEX → `LengthBlockPacket`s. -/
@[expose] def lengthRoundTripGVGPackets : List LengthBlockPacket :=
  match vexToGhidraLengthPackets ghidraLengthFixtureAsVex with
  | .ok ps => ps
  | .error _ => []

@[expose] def lengthRoundTripGVG : List Instr :=
  lengthPacketsToInstrs lengthRoundTripGVGPackets

theorem lengthRoundTrip_GVG_ok :
    vexToGhidraLengthPackets ghidraLengthFixtureAsVex = .ok lengthRoundTripGVGPackets := by
  have h : (vexToGhidraLengthPackets ghidraLengthFixtureAsVex).isOk = true := by
    set_option maxRecDepth 100000 in
    decide +kernel
  unfold lengthRoundTripGVGPackets
  cases htr : vexToGhidraLengthPackets ghidraLengthFixtureAsVex with
  | error _ => rw [htr] at h; cases h
  | ok _ => rfl

/-- Exact single-instruction `(pc, size)` preservation on `G → V → G` for `sqlite3VarintLen`! -/
theorem lengthRoundTrip_GVG_exact_marks :
    lengthRoundTripGVGPackets.map (·.bodyMarks) = code.map (fun i => [⟨i.pc, i.size⟩]) := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- Concrete `G → V → G` round-trip equivalence over ALL `UInt64` and opaque caller state `σ`! -/
theorem lengthRoundTrip_GVG_eq {σ : Type} (x : UInt64) (caller : σ)
    {fuel : Nat} (hfuel : budget + 1 ≤ fuel) :
    runGhidraLength lengthRoundTripGVG fuel x caller =
      runGhidraLength code fuel x caller := by
  have hv := ghidraLengthFixture_run_eq ghidraLengthFixture_to_vex_ok x caller (fuel := budget) (Nat.le_refl _)
  have hgvg := vexToGhidraLengthPackets_preserves_ok lengthRoundTrip_GVG_ok hfuel hv
  have hg : runGhidraLength code fuel x caller = .ok (measured x, caller) := by
    have h32 := Silmaril.Machine.Ghidra.Varint.length_eq x caller
    unfold Silmaril.Machine.Ghidra.Varint.runLength at h32
    unfold runGhidraLength
    cases hex : Silmaril.Machine.Ghidra.Varint.execute code budget 0 { rdi := x.toNat } with
    | error _ => simp [hex, Except.bind, bind] at h32
    | ok r =>
      simp only [hex, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h32
      rw [varint_execute_fuel_mono (by omega) hex]
      simp [Except.bind, bind, pure, Except.pure, h32.1]
  rw [lengthRoundTripGVG, hgvg, hg]

/-- Concrete cross-lift equivalence: the independently lifted LibVEX program (`Fixture.vexLengthBlocks`)
and the independently lifted Ghidra P-code program (`code`) agree for ALL `x : UInt64`,
and BOTH translated targets AND BOTH round-trips agree with BOTH original lifts AND `measured x`. -/
theorem length_bidirectional_all_agree {σ : Type} (x : UInt64) (caller : σ) :
    Vex.runLength Fixture.vexLengthBlocks vexLengthBudget x caller = .ok (measured x, caller) ∧
    Silmaril.Machine.Ghidra.Varint.runLength x caller = .ok (measured x, caller) ∧
    runGhidraLength vexLengthFixtureAsGhidra (vexLengthBudget + 1) x caller = .ok (measured x, caller) ∧
    Vex.runLength ghidraLengthFixtureAsVex budget x caller = .ok (measured x, caller) ∧
    Vex.runLength lengthRoundTripVGV (vexLengthBudget + 1) x caller = .ok (measured x, caller) ∧
    runGhidraLength lengthRoundTripGVG (budget + 1) x caller = .ok (measured x, caller) :=
  ⟨vexLength_run_eq x caller vexLengthBudget (Nat.le_refl _),
   Silmaril.Machine.Ghidra.Varint.length_eq x caller,
   vexLengthFixture_to_ghidra_eq x caller (Nat.le_refl _),
   ghidraLengthFixture_run_eq ghidraLengthFixture_to_vex_ok x caller (Nat.le_refl _),
   by rw [lengthRoundTrip_VGV_eq x caller (Nat.le_refl _)]
      exact vexLength_run_eq x caller (vexLengthBudget + 1) (by omega),
   by rw [lengthRoundTrip_GVG_eq x caller (Nat.le_refl _)]
      have h32 := Silmaril.Machine.Ghidra.Varint.length_eq x caller
      unfold Silmaril.Machine.Ghidra.Varint.runLength at h32
      unfold runGhidraLength
      cases hex : Silmaril.Machine.Ghidra.Varint.execute code budget 0 { rdi := x.toNat } with
      | error _ => simp [hex, Except.bind, bind] at h32
      | ok r =>
        simp only [hex, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h32
        rw [varint_execute_fuel_mono (by omega) hex]
        simp [Except.bind, bind, pure, Except.pure, h32.1]⟩

/-- Aggregate checked admission, exact `IMark` preservation, and six-way agreement for
`sqlite3VarintLen` over all `x : UInt64` and arbitrary opaque caller state `σ`. -/
theorem length_checked_all_six_agree :
    ∃ gVex vGhidra vgv gvg,
      ghidraLengthToVex code = .ok gVex ∧
      vexToGhidraLengthPackets Fixture.vexLengthBlocks = .ok vGhidra ∧
      ghidraLengthPacketsToVex vGhidra = .ok vgv ∧
      vexToGhidraLengthPackets gVex = .ok gvg ∧
      vgv.map extractBlockMarks = Fixture.vexLengthBlocks.map extractBlockMarks ∧
      gvg.map (·.bodyMarks) = code.map (fun i => [⟨i.pc, i.size⟩]) ∧
      ∀ {σ : Type} (x : UInt64) (caller : σ),
        Vex.runLength Fixture.vexLengthBlocks 12 x caller = .ok (measured x, caller) ∧
        Silmaril.Machine.Ghidra.Varint.runLength x caller = .ok (measured x, caller) ∧
        runGhidraLength (lengthPacketsToInstrs vGhidra) 13 x caller = .ok (measured x, caller) ∧
        Vex.runLength gVex budget x caller = .ok (measured x, caller) ∧
        Vex.runLength vgv 13 x caller = .ok (measured x, caller) ∧
        runGhidraLength (lengthPacketsToInstrs gvg) (budget + 1) x caller = .ok (measured x, caller) :=
  ⟨ghidraLengthFixtureAsVex,
   vexLengthFixtureAsPackets,
   lengthRoundTripVGV,
   lengthRoundTripGVGPackets,
   ghidraLengthFixture_to_vex_ok,
   vexLengthFixture_to_packets_ok,
   lengthRoundTrip_VGV_ok,
   lengthRoundTrip_GVG_ok,
   lengthRoundTrip_VGV_exact_marks,
   lengthRoundTrip_GVG_exact_marks,
   fun x caller => length_bidirectional_all_agree x caller⟩

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
