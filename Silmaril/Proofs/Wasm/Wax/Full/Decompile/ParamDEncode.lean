module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTypeSectionThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFuncSectionThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeExportSectionThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeInstrsAppendThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardThms
public import Silmaril.Wasm.Binary.Core.Modules
public import Silmaril.Wasm.Binary.Core.Readback.Thms

@[expose] public section

/-! # Proofs: the production encoder on the declared-locals profile

Generic facts first (runs of equal locals, wide `local.set`/`local.get` indices), then the
instruction and framing bounds for `dCode f`, then encoder success on `dMod f`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DEncode

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f : Except ε β) = f a := rfl

theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

/-! ## LEB128 -/

theorem encU_small {n : Nat} (h : n < 128) : encU n = [UInt8.ofNat n] := by
  rw [encU.eq_1]
  simp [h]

theorem encU_length_le_five {n : Nat} (h : n < 2 ^ 32) : (encU n).length ≤ 5 := by
  rw [encU]
  split
  · simp
  · rw [encU]
    split
    · simp
    · rw [encU]
      split
      · simp
      · rw [encU]
        split
        · simp
        · rw [encU]
          split
          · simp
          · omega

theorem encU32_ok {n : Nat} (h : n < 2 ^ 32) : encU32 n = .ok (encU n) := by
  simp only [encU32, h, ↓reduceIte]
  rfl

/-! ## Runs of equal locals -/

theorem encValType_num (v : NumType) : encValType (.num v) = .ok [numTypeByte v] := by
  cases v <;> rfl

theorem groupLocals_replicate_succ (n : Nat) (x : ValType) :
    groupLocals (List.replicate (n + 1) x) = [(n + 1, x)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, groupLocals, ih]
    simp

theorem encLocals_replicate_zero (x : ValType) : encLocals (List.replicate 0 x) = .ok [0] := by
  change (Except.ok (encU 0 ++ []) : Except String (List UInt8)) = .ok [0]
  rw [encU_small (by decide)]
  rfl

theorem encLocals_replicate_succ (n : Nat) (x : ValType) {vb : List UInt8}
    (hn : n + 1 < 2 ^ 32) (hv : encValType x = .ok vb) :
    encLocals (List.replicate (n + 1) x) = .ok (encU 1 ++ encU (n + 1) ++ vb) := by
  unfold encLocals
  rw [groupLocals_replicate_succ]
  simp only [encVec, encList, List.length_cons, List.length_nil, Nat.zero_add,
    encU32_ok (show 1 < 2 ^ 32 by decide), encU32_ok hn, hv, ok_bind, pure_ok]
  simp

theorem encLocals_replicate (n : Nat) (v : NumType) (hn : n < 2 ^ 32) :
    encLocals (List.replicate n (.num v)) =
      .ok (if n = 0 then [0] else encU 1 ++ encU n ++ [numTypeByte v]) := by
  cases n with
  | zero => exact encLocals_replicate_zero _
  | succ n =>
    rw [encLocals_replicate_succ n _ hn (encValType_num v)]
    simp

theorem encLocals_replicate_length (n : Nat) (v : NumType) (hn : n < 2 ^ 32) :
    ∃ lb, encLocals (List.replicate n (.num v)) = .ok lb ∧ lb.length ≤ 7 := by
  refine ⟨_, encLocals_replicate n v hn, ?_⟩
  split
  · simp
  · have h1 : (encU 1).length = 1 := by rw [encU_small (by decide)]; rfl
    have h5 := encU_length_le_five hn
    simp only [List.length_append, List.length_cons, List.length_nil, h1]
    omega

/-! ## Wide indices -/

theorem encInstrs_localSet_wide (k : Fin (2 ^ 32)) :
    encInstrs [Instr.localSet ⟨k⟩] = .ok ([0x21] ++ encU k.val) := by
  simp only [encInstrs, encInstr, encIdx, Idx.toNat, ok_bind, pure_ok, List.append_nil]

theorem encInstrs_localGet_wide (k : Fin (2 ^ 32)) :
    encInstrs [Instr.localGet ⟨k⟩] = .ok ([0x20] ++ encU k.val) := by
  simp only [encInstrs, encInstr, encIdx, Idx.toNat, ok_bind, pure_ok, List.append_nil]

theorem length_wide (b : UInt8) (k : Fin (2 ^ 32)) : ([b] ++ encU k.val).length ≤ 6 := by
  have := encU_length_le_five k.isLt
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-! ## The body -/

theorem encInstrs_set_bound (t : IntType) (k : Nat) (a : OpTree) :
    ∃ bs, encInstrs (xsetCode (k, a.toX t)) = .ok bs ∧ bs.length ≤ instrBound a + 6 := by
  obtain ⟨ba, ha, la⟩ := encInstrs_tree_bound t a
  refine ⟨ba ++ ([0x21] ++ encU (Convert.idx k).val), ?_, ?_⟩
  · simp only [xsetCode, OpTree.toX_code]
    exact encInstrs_append_ok ha (encInstrs_localSet_wide _)
  · have := length_wide 0x21 (Convert.idx k)
    simp only [List.length_append] at this ⊢
    omega

theorem encInstrs_writes_bound (t : IntType) {m : Nat} : ∀ ws : List (Fin m × OpTree),
    ∃ bs, encInstrs ((ws.map fun w => (w.1.val, w.2.toX t)).flatMap xsetCode) = .ok bs ∧
      bs.length ≤ (ws.map fun w => instrBound w.2 + 6).sum
  | [] => ⟨[], rfl, by simp⟩
  | w :: ws => by
      obtain ⟨b1, h1, l1⟩ := encInstrs_set_bound t w.1.val w.2
      obtain ⟨b2, h2, l2⟩ := encInstrs_writes_bound t ws
      refine ⟨b1 ++ b2, ?_, ?_⟩
      · simp only [List.map_cons, List.flatMap_cons]
        exact encInstrs_append_ok h1 h2
      · simp only [List.map_cons, List.sum_cons, List.length_append]
        omega

theorem encInstrs_dCode_bound (f : DFn) :
    ∃ bs, encInstrs (dCode f) = .ok bs ∧ bs.length ≤ dBound f := by
  obtain ⟨b1, h1, l1⟩ := encInstrs_writes_bound f.t f.ws
  refine ⟨b1 ++ ([0x20] ++ encU (Convert.idx f.r.val).val), ?_, ?_⟩
  · exact encInstrs_append_ok h1 (encInstrs_localGet_wide _)
  · have := length_wide 0x20 (Convert.idx f.r.val)
    simp only [dBound, List.length_append] at this ⊢
    omega

theorem encExpr_dCode_bound (f : DFn) :
    ∃ bs, encExpr (dCode f) = .ok bs ∧ bs.length ≤ dBound f + 1 := by
  obtain ⟨b, hb, lb⟩ := encInstrs_dCode_bound f
  refine ⟨b ++ [0x0B], ?_, ?_⟩
  · simp [encExpr, hb]
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem dCode_dataIdxs (f : DFn) : (dCode f).flatMap Instr.dataIdxs = [] := by
  have htree : ∀ a : OpTree, (a.code f.t).flatMap Instr.dataIdxs = [] := by
    intro a
    induction a with
    | param k => simp [OpTree.code, Instr.dataIdxs]
    | bin o a b iha ihb => simp [OpTree.code, Instr.dataIdxs, iha, ihb]
  have hw : ∀ ws : List (Fin (2 + f.nl) × OpTree),
      ((ws.map fun w => (w.1.val, w.2.toX f.t)).flatMap xsetCode).flatMap Instr.dataIdxs =
        [] := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simp [xsetCode, OpTree.toX_code, htree, Instr.dataIdxs, ih]
  simp [dCode, hw, Instr.dataIdxs]

/-! ## The module -/

theorem dMod_funcs (f : DFn) : (dMod f).funcs = [dFunc f] := by
  show [Func.mk _ ((List.replicate f.nl (NumType.int f.t)).map ValType.num) _] = _
  rw [List.map_replicate]
  rfl

theorem dMod_encode_admitted (f : DFn) :
    ((true && !(dMod f).data.isEmpty) ||
      (codesDataIdxs ((dMod f).funcs.map fun f => (f.locals, f.body))).isEmpty) = true := by
  rw [dMod_funcs]
  simp [dFunc, codesDataIdxs, Expr.dataIdxs, dCode_dataIdxs f]

theorem dMod_withinLocalsLimit (f : DFn) (hnl : f.nl ≤ Decode.maxLocals) :
    WithinLocalsLimit (dMod f) := by
  intro g hg
  rw [dMod_funcs, List.mem_singleton] at hg
  subst hg
  simpa [dFunc] using hnl

theorem nl_lt (f : DFn) : f.nl < 2 ^ 32 := by
  have := f.bounded
  omega

theorem dLocals_length (f : DFn) : (dFunc f).locals.length < 2 ^ 32 := by
  simpa [dFunc] using nl_lt f

/-- **Bound use 1.** `encCode` frames the entry with `encU32 (locals ++ expr).length`: at most
seven locals bytes and `dBound f + 1` expression bytes. -/
theorem encCode_d_eq (f : DFn) (hbound : dBound f + 8 < 2 ^ 32) :
    ∃ l body, encLocals (List.replicate f.nl (.num (.int f.t))) = .ok l ∧
      encExpr (dCode f) = .ok body ∧ (l ++ body).length ≤ dBound f + 8 ∧
      encCode (dFunc f) = .ok (encU (l ++ body).length ++ (l ++ body)) := by
  obtain ⟨l, hl, ll⟩ := encLocals_replicate_length f.nl (.int f.t) (nl_lt f)
  obtain ⟨body, hbody, lb⟩ := encExpr_dCode_bound f
  have hlen : (l ++ body).length ≤ dBound f + 8 := by
    simp only [List.length_append]
    omega
  exact ⟨l, body, hl, hbody, hlen,
    encCode_eq_of_parts (f := dFunc f) hl hbody (dLocals_length f) (by omega)⟩

/-- **Bound use 2.** `encSection 10` frames the code vector with `encU32` of its length: the
count byte, at most five bytes of entry size, then at most `dBound f + 8` bytes of entry. -/
theorem encCodeSection_d_ok (f : DFn) (hbound : dBound f + 14 < 2 ^ 32) :
    ∃ co, encVec encCode (dMod f).funcs = .ok co ∧ co.length ≤ dBound f + 14 ∧
      encSection 10 (dMod f).funcs.length co = .ok ([10] ++ encU co.length ++ co) := by
  obtain ⟨l, body, -, -, hlen, hcode⟩ := encCode_d_eq f (by omega)
  have hu := encU_length_le_five (show (l ++ body).length < 2 ^ 32 by omega)
  have h1 : (encU 1).length = 1 := by rw [encU_small (by decide)]; rfl
  refine ⟨encU 1 ++ encU (l ++ body).length ++ (l ++ body), ?_, ?_, ?_⟩
  · rw [dMod_funcs]
    simp only [encVec, encList, List.length_cons, List.length_nil, Nat.zero_add,
      encU32_ok (show 1 < 2 ^ 32 by decide), hcode, ok_bind]
    simp only [pure_ok, ok_bind, List.append_nil, List.append_assoc]
  · simp only [List.length_append] at hu hlen ⊢
    omega
  · have hpay : (encU 1 ++ encU (l ++ body).length ++ (l ++ body)).length < 2 ^ 32 := by
      simp only [List.length_append] at hu hlen ⊢
      omega
    rw [dMod_funcs]
    unfold encSection
    simp only [List.length_singleton, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32, hpay]
    rfl

theorem encodeModule_ok (f : DFn) (hbound : dBound f + 14 < 2 ^ 32) :
    ∃ bs, encodeModule? (dMod f) = .ok bs := by
  obtain ⟨tyb, hty, gty⟩ := encTypeSection_tree_eq f.t (.param 0)
  obtain ⟨hfn, gfn⟩ := encFuncSection_tree_eq f.t (.param 0)
  obtain ⟨hex, gex⟩ := encExportSection_tree_eq f.t (.param 0)
  obtain ⟨co, hco, -, gco⟩ := encCodeSection_d_ok f hbound
  have hty' : encVec encRecType (dMod f).types = .ok tyb := hty
  have gty' : encSection 1 (dMod f).types.length tyb = .ok ([1] ++ encU tyb.length ++ tyb) :=
    gty
  have hfn' : encVec (fun g : Func => pure (encIdx g.type)) (dMod f).funcs =
      .ok (encU 1 ++ encU 0) := by
    rw [dMod_funcs]
    exact hfn
  have gfn' : encSection 3 (dMod f).funcs.length (encU 1 ++ encU 0) =
      .ok ([3] ++ encU (encU 1 ++ encU 0).length ++ (encU 1 ++ encU 0)) := gfn
  have hex' : encVec encExport (dMod f).exports =
      .ok (encU 1 ++ [3, 114, 117, 110, 0, 0]) := hex
  have gex' : encSection 7 (dMod f).exports.length (encU 1 ++ [3, 114, 117, 110, 0, 0]) =
      .ok ([7] ++ encU (encU 1 ++ [3, 114, 117, 110, 0, 0]).length ++
        (encU 1 ++ [3, 114, 117, 110, 0, 0])) := gex
  have h0 : encU32 0 = .ok (encU 0) := rfl
  have him : encVec encImport (dMod f).imports = .ok (encU 0 ++ []) := rfl
  have hme : encVec encMemory (dMod f).memories = .ok (encU 0 ++ []) := rfl
  have htg : encVec (fun t : TagType => pure (encTagType t)) (dMod f).tags =
      .ok (encU 0 ++ []) := rfl
  have hgl : encVec encGlobal (dMod f).globals = .ok (encU 0 ++ []) := rfl
  have hda : encVec encData (dMod f).data = .ok (encU 0 ++ []) := rfl
  have hdc : encU32 (dMod f).data.length = .ok (encU 0) := h0
  have htb : encVec (encTableWith encExpr) (dMod f).tables = .ok (encU 0 ++ []) := rfl
  have hel : encVec encElem (dMod f).elems = .ok (encU 0 ++ []) := rfl
  have g2 : encSection 2 (dMod f).imports.length (encU 0 ++ []) = .ok [] := rfl
  have g4 : encSection 4 (dMod f).tables.length (encU 0 ++ []) = .ok [] := rfl
  have g5 : encSection 5 (dMod f).memories.length (encU 0 ++ []) = .ok [] := rfl
  have g13 : encSection 13 (dMod f).tags.length (encU 0 ++ []) = .ok [] := rfl
  have g6 : encSection 6 (dMod f).globals.length (encU 0 ++ []) = .ok [] := rfl
  have g8 : encSection 8 (if (dMod f).start.isSome then 1 else 0)
      (encStart (dMod f).start) = .ok [] := rfl
  have g9 : encSection 9 (dMod f).elems.length (encU 0 ++ []) = .ok [] := rfl
  have g12 : encSection 12 (if (true && !(dMod f).data.isEmpty) = true then 1 else 0)
      (encU 0) = .ok [] := rfl
  have g11 : encSection 11 (dMod f).data.length (encU 0 ++ []) = .ok [] := rfl
  unfold encodeModule? encodeModuleWith?
  simp only [dMod_encode_admitted f, ↓reduceIte]
  simp only [hty', him, hfn', hme, htg, hgl, hex', hco, hda, hdc, htb, hel, ok_bind,
    gty', g2, gfn', g4, g5, g13, g6, gex', g8, g9, g12, gco, g11]
  exact ⟨_, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DEncode
