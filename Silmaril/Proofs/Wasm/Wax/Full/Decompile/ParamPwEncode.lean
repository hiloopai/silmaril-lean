module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTypeSectionThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFuncSectionThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeExportSectionThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeInstrsAppendThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardThms
public import Silmaril.Wasm.Binary.Core.Modules

@[expose] public section

/-! # Proofs: the production encoder succeeds on the parameter-write subprofile

`code t ws e` and `bound ws e` are the bodies of the header's `pwCode` and `pwBound`; the header
restates every theorem with those names, which unfold to these. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The function body of `pwMod t ws e` (the header's `pwCode`). -/
def code (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) : List Instr :=
  (ws.map fun w => (w.1.val, w.2.toX t)).flatMap xsetCode ++ (e.toX t).code

/-- The instruction-byte bound (the header's `pwBound`). -/
def bound (ws : List (Fin 2 × OpTree)) (e : OpTree) : Nat :=
  (ws.map fun w => instrBound w.2 + 2).sum + instrBound e

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f : Except ε β) = f a := rfl

theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

theorem pwMod_eq_treeMod (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    pwMod t ws e = treeMod t (code t ws e) := rfl

theorem idx_fin2 (k : Fin 2) : Convert.idx k.val = ⟨k.val, by omega⟩ :=
  Fin.ext (Nat.mod_eq_of_lt (by omega))

theorem toX_code (t : IntType) : ∀ a : OpTree, (a.toX t).code = a.code t
  | .param k => by simp only [OpTree.toX, XTree.code, OpTree.code, idx_fin2]
  | .bin o a b => by simp only [OpTree.toX, XTree.code, OpTree.code, toX_code t a, toX_code t b]

theorem encU_fin2 (k : Fin 2) : encU k.val = [UInt8.ofNat k.val] := by
  rw [encU.eq_1]
  simp [show k.val < 128 by omega]

/-- `local.set k` with `k < 2` encodes as two bytes. -/
theorem encInstrs_localSet (k : Fin 2) :
    encInstrs [Instr.localSet ⟨Convert.idx k.val⟩] = .ok [0x21, UInt8.ofNat k.val] := by
  simp only [encInstrs, encInstr, encIdx]
  rw [show ({ value := Convert.idx k.val } : Idx .local).toNat = k.val from
    Nat.mod_eq_of_lt (by omega), encU_fin2]
  rfl

theorem encInstrs_set_bound (t : IntType) (k : Fin 2) (a : OpTree) :
    ∃ bs, encInstrs (xsetCode (k.val, a.toX t)) = .ok bs ∧ bs.length ≤ instrBound a + 2 := by
  obtain ⟨ba, ha, la⟩ := encInstrs_tree_bound t a
  refine ⟨ba ++ [0x21, UInt8.ofNat k.val], ?_, ?_⟩
  · simp only [xsetCode, toX_code]
    exact encInstrs_append_ok ha (encInstrs_localSet k)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem encInstrs_writes_bound (t : IntType) : ∀ ws : List (Fin 2 × OpTree),
    ∃ bs, encInstrs ((ws.map fun w => (w.1.val, w.2.toX t)).flatMap xsetCode) = .ok bs ∧
      bs.length ≤ (ws.map fun w => instrBound w.2 + 2).sum
  | [] => ⟨[], rfl, by simp⟩
  | w :: ws => by
      obtain ⟨b1, h1, l1⟩ := encInstrs_set_bound t w.1 w.2
      obtain ⟨b2, h2, l2⟩ := encInstrs_writes_bound t ws
      refine ⟨b1 ++ b2, ?_, ?_⟩
      · simp only [List.map_cons, List.flatMap_cons]
        exact encInstrs_append_ok h1 h2
      · simp only [List.map_cons, List.sum_cons, List.length_append]
        omega

theorem encInstrs_code_bound (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∃ bs, encInstrs (code t ws e) = .ok bs ∧ bs.length ≤ bound ws e := by
  obtain ⟨b1, h1, l1⟩ := encInstrs_writes_bound t ws
  obtain ⟨b2, h2, l2⟩ := encInstrs_tree_bound t e
  refine ⟨b1 ++ b2, ?_, ?_⟩
  · simp only [code, toX_code]
    exact encInstrs_append_ok h1 h2
  · simp only [bound, List.length_append]
    omega

theorem encExpr_code_bound (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∃ bs, encExpr (code t ws e) = .ok bs ∧ bs.length ≤ bound ws e + 1 := by
  obtain ⟨b, hb, lb⟩ := encInstrs_code_bound t ws e
  refine ⟨b ++ [0x0B], ?_, ?_⟩
  · simp [encExpr, hb]
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem code_dataIdxs (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    (code t ws e).flatMap Instr.dataIdxs = [] := by
  have htree : ∀ a : OpTree, (a.code t).flatMap Instr.dataIdxs = [] := by
    intro a
    induction a with
    | param k => simp [OpTree.code, Instr.dataIdxs]
    | bin o a b iha ihb => simp [OpTree.code, Instr.dataIdxs, iha, ihb]
  have hw : ∀ ws : List (Fin 2 × OpTree),
      ((ws.map fun w => (w.1.val, w.2.toX t)).flatMap xsetCode).flatMap Instr.dataIdxs = [] := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simp [xsetCode, toX_code, htree, Instr.dataIdxs, ih]
  simp [code, toX_code, htree, hw]

theorem pwMod_encode_admitted (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ((true && !(pwMod t ws e).data.isEmpty) ||
      (codesDataIdxs ((pwMod t ws e).funcs.map fun f => (f.locals, f.body))).isEmpty) = true := by
  rw [pwMod_eq_treeMod]
  simp [treeMod, codesDataIdxs, Expr.dataIdxs, code_dataIdxs t ws e]

theorem encLocals_nil : encLocals ([] : List ValType) = .ok [0] := by
  simp [encLocals, encVec, encList, encU32, groupLocals]
  rw [encU.eq_1]
  simp
  rfl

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

/-- **Bound use 1.** `encCode` frames the entry with `encU32 (locals ++ expr).length`; the empty
locals vector is one byte, so the frame fits under `bound + 2 < 2 ^ 32`. -/
theorem encCode_eq (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hbound : bound ws e + 2 < 2 ^ 32) :
    ∃ body, encExpr (code t ws e) = .ok body ∧
      encCode (Func.mk ⟨⟨0, by decide⟩⟩ [] (code t ws e)) =
        .ok (encU ([0] ++ body).length ++ ([0] ++ body)) := by
  obtain ⟨body, hbody, hlen⟩ := encExpr_code_bound t ws e
  have hcode : ([0] ++ body).length < 2 ^ 32 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  exact ⟨body, hbody, encCode_eq_of_parts
    (f := Func.mk ⟨⟨0, by decide⟩⟩ [] (code t ws e)) (l := [0]) (e := body)
    encLocals_nil hbody (by change ([] : List ValType).length < 2 ^ 32; decide) hcode⟩

theorem encCodeVec_eq (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hbound : bound ws e + 2 < 2 ^ 32) :
    ∃ body, encExpr (code t ws e) = .ok body ∧
      encVec encCode (pwMod t ws e).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) := by
  obtain ⟨body, hbody, hcode⟩ := encCode_eq t ws e hbound
  refine ⟨body, hbody, ?_⟩
  have hfuncs : (pwMod t ws e).funcs = [Func.mk ⟨⟨0, by decide⟩⟩ [] (code t ws e)] := rfl
  have h1 : encU32 1 = .ok (encU 1) := rfl
  rw [hfuncs]
  simp only [encVec, encList, List.length_cons, List.length_nil, Nat.zero_add, h1, hcode,
    ok_bind]
  simp only [pure_ok, ok_bind, List.append_nil, List.append_assoc]

/-- **Bound use 2.** `encSection 10` frames the code vector with `encU32` of its length: the
count byte, at most five bytes of entry size, the locals byte and the expression, so at most
`bound + 8` bytes. -/
theorem encCodeSection_eq (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hbound : bound ws e + 8 < 2 ^ 32) :
    ∃ body, encExpr (code t ws e) = .ok body ∧
      encVec encCode (pwMod t ws e).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length < 2 ^ 32 ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) := by
  obtain ⟨body, hbody, hvec⟩ := encCodeVec_eq t ws e (by omega)
  obtain ⟨body0, hbody0, hlen⟩ := encExpr_code_bound t ws e
  obtain rfl : body = body0 := Except.ok.inj (hbody.symm.trans hbody0)
  have hentry : ([0] ++ body).length < 2 ^ 32 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hu := encU_length_le_five hentry
  have hcount : (encU 1).length = 1 := by
    rw [encU.eq_1]
    simp
  have hpay : (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length < 2 ^ 32 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega
  refine ⟨body, hbody, hvec, hpay, ?_⟩
  unfold encSection
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32, hpay]
  rfl

theorem encodeModule_ok (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hbound : bound ws e + 8 < 2 ^ 32) :
    ∃ bs, encodeModule? (pwMod t ws e) = .ok bs := by
  obtain ⟨tyb, hty, gty⟩ := encTypeSection_tree_eq t (.param 0)
  obtain ⟨hfn, gfn⟩ := encFuncSection_tree_eq t (.param 0)
  obtain ⟨hex, gex⟩ := encExportSection_tree_eq t (.param 0)
  obtain ⟨body, -, hco, -, gco⟩ := encCodeSection_eq t ws e hbound
  have hty' : encVec encRecType (pwMod t ws e).types = .ok tyb := hty
  have gty' : encSection 1 (pwMod t ws e).types.length tyb = .ok ([1] ++ encU tyb.length ++ tyb) :=
    gty
  have hfn' : encVec (fun f : Func => pure (encIdx f.type)) (pwMod t ws e).funcs =
      .ok (encU 1 ++ encU 0) := hfn
  have gfn' : encSection 3 (pwMod t ws e).funcs.length (encU 1 ++ encU 0) =
      .ok ([3] ++ encU (encU 1 ++ encU 0).length ++ (encU 1 ++ encU 0)) := gfn
  have hex' : encVec encExport (pwMod t ws e).exports =
      .ok (encU 1 ++ [3, 114, 117, 110, 0, 0]) := hex
  have gex' : encSection 7 (pwMod t ws e).exports.length (encU 1 ++ [3, 114, 117, 110, 0, 0]) =
      .ok ([7] ++ encU (encU 1 ++ [3, 114, 117, 110, 0, 0]).length ++
        (encU 1 ++ [3, 114, 117, 110, 0, 0])) := gex
  have gco' : encSection 10 (pwMod t ws e).funcs.length
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
      .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
        (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) := gco
  have h0 : encU32 0 = .ok (encU 0) := rfl
  have him : encVec encImport (pwMod t ws e).imports = .ok (encU 0 ++ []) := rfl
  have hme : encVec encMemory (pwMod t ws e).memories = .ok (encU 0 ++ []) := rfl
  have htg : encVec (fun t : TagType => pure (encTagType t)) (pwMod t ws e).tags =
      .ok (encU 0 ++ []) := rfl
  have hgl : encVec encGlobal (pwMod t ws e).globals = .ok (encU 0 ++ []) := rfl
  have hda : encVec encData (pwMod t ws e).data = .ok (encU 0 ++ []) := rfl
  have hdc : encU32 (pwMod t ws e).data.length = .ok (encU 0) := h0
  have htb : encVec (encTableWith encExpr) (pwMod t ws e).tables = .ok (encU 0 ++ []) := rfl
  have hel : encVec encElem (pwMod t ws e).elems = .ok (encU 0 ++ []) := rfl
  have g2 : encSection 2 (pwMod t ws e).imports.length (encU 0 ++ []) = .ok [] := rfl
  have g4 : encSection 4 (pwMod t ws e).tables.length (encU 0 ++ []) = .ok [] := rfl
  have g5 : encSection 5 (pwMod t ws e).memories.length (encU 0 ++ []) = .ok [] := rfl
  have g13 : encSection 13 (pwMod t ws e).tags.length (encU 0 ++ []) = .ok [] := rfl
  have g6 : encSection 6 (pwMod t ws e).globals.length (encU 0 ++ []) = .ok [] := rfl
  have g8 : encSection 8 (if (pwMod t ws e).start.isSome then 1 else 0)
      (encStart (pwMod t ws e).start) = .ok [] := rfl
  have g9 : encSection 9 (pwMod t ws e).elems.length (encU 0 ++ []) = .ok [] := rfl
  have g12 : encSection 12 (if (true && !(pwMod t ws e).data.isEmpty) = true then 1 else 0)
      (encU 0) = .ok [] := rfl
  have g11 : encSection 11 (pwMod t ws e).data.length (encU 0 ++ []) = .ok [] := rfl
  unfold encodeModule? encodeModuleWith?
  simp only [pwMod_encode_admitted t ws e, ↓reduceIte]
  simp only [hty', him, hfn', hme, htg, hgl, hex', hco, hda, hdc, htb, hel, ok_bind,
    gty', g2, gfn', g4, g5, g13, g6, gex', g8, g9, g12, gco', g11]
  exact ⟨_, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode
