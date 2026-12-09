module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Thms
public import Silmaril.Wasm.Binary.Core.Modules
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDEncode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerBridge

@[expose] public section

/-! # Proofs: the production encoder on `ktreesMod fs` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

variable {t : IntType}

theorem code_toX (c : KTree t) : c.toX.code = c.code := by
  induction c with
  | param k =>
    have hk := k.isLt
    simp only [KTree.toX, XTree.code, KTree.code, Convert.idx]
    congr 3
    apply Fin.ext
    simp only
    omega
  | lit b => rfl
  | bin o a b iha ihb => simp only [KTree.toX, XTree.code, KTree.code, iha, ihb]
  | call j a b iha ihb =>
    simp only [KTree.toX, XTree.code, XTree.codes, KTree.code, iha, ihb, List.append_nil]

theorem encOk_toX (c : KTree t) : c.toX.encOk = true := by
  induction c with
  | param k => rfl
  | lit b => rfl
  | bin o a b iha ihb => simp only [KTree.toX, XTree.encOk, iha, ihb, Bool.and_self]
  | call j a b iha ihb =>
    simp only [KTree.toX, XTree.encOk, XTree.encOks, iha, ihb, Bool.and_self]

theorem code_dataIdxs (c : KTree t) : c.code.flatMap Binary.Core.Instr.dataIdxs = [] := by
  induction c with
  | param k => simp [KTree.code, Binary.Core.Instr.dataIdxs]
  | lit b => simp [KTree.code, Binary.Core.Instr.dataIdxs]
  | bin o a b iha ihb => simp [KTree.code, Binary.Core.Instr.dataIdxs, iha, ihb]
  | call j a b iha ihb => simp [KTree.code, Binary.Core.Instr.dataIdxs, iha, ihb]

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f : Except ε β) = f a := rfl

theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

theorem encU32_ok {n : Nat} (h : n < 2 ^ 32) : encU32 n = .ok (encU n) :=
  DEncode.encU32_ok h

theorem encU_zero_length : (encU 0).length = 1 := by
  rw [encU]; simp

theorem encU_le_five {n : Nat} (h : n < 2 ^ 32) : (encU n).length ≤ 5 :=
  DEncode.encU_length_le_five h

/-- A function's code entry, within `kCodeEntryBound`. -/
theorem encCode_kfn_le (f : KFn) (h : kCodeEntryBound f < 2 ^ 32) :
    ∃ b, encCode (kfnFunc f) = .ok b ∧ b.length ≤ kCodeEntryBound f := by
  obtain ⟨e, he, le⟩ := encExpr_xtree_bound f.2.toX (encOk_toX f.2)
  rw [code_toX] at he
  have hl : encLocals [] = .ok (encU 0 ++ []) := rfl
  simp only [kCodeEntryBound] at h ⊢
  have h0 := encU_zero_length
  have hn : (encU 0 ++ [] ++ e).length < 2 ^ 32 := by
    simp only [List.length_append, h0, List.length_nil]; omega
  refine ⟨encU (encU 0 ++ [] ++ e).length ++ (encU 0 ++ [] ++ e), ?_, ?_⟩
  · unfold encCode kfnFunc
    split
    · simp only [hl, he, ok_bind, encU32_ok hn, pure_ok]
    · rename_i hc; exact absurd (by simp) hc
  · have := encU_le_five hn
    simp only [List.length_append, h0, List.length_nil] at this ⊢
    omega

/-! ## Sums -/

theorem le_sum_map_of_mem {α : Type} (g : α → Nat) {xs : List α} {a : α} (h : a ∈ xs) :
    g a ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem mul_length_le_sum {α : Type} (g : α → Nat) (c : Nat) (hc : ∀ a, c ≤ g a) :
    ∀ xs : List α, c * xs.length ≤ (xs.map g).sum
  | [] => by simp
  | x :: xs => by
    have := mul_length_le_sum g c hc xs
    have := hc x
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

theorem sum_map_const {α : Type} (c : Nat) :
    ∀ xs : List α, (xs.map fun _ => c).sum = c * xs.length
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, sum_map_const c xs, List.length_cons, Nat.mul_succ]
    omega

theorem length_lt_of_code (fs : List (String × KFn)) (h : kModCodeBound fs < 2 ^ 32) :
    5 + 7 * fs.length < 2 ^ 32 := by
  have := mul_length_le_sum (fun p : String × KFn => kCodeEntryBound p.2) 7
    (fun p => by simp [kCodeEntryBound]) fs
  simp only [kModCodeBound] at h
  omega

/-! ## Sections -/

theorem encList_map {α β : Type} (f : β → Except String (List UInt8)) (h : α → β) :
    ∀ xs : List α, encList f (xs.map h) = encList (f ∘ h) xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, encList, encList_map f h xs, Function.comp]

theorem encVec_map {α β : Type} (f : β → Except String (List UInt8)) (h : α → β)
    (xs : List α) : encVec f (xs.map h) = encVec (f ∘ h) xs := by
  simp only [encVec, List.length_map, encList_map]

theorem typeSection (fs : List (String × KFn)) :
    ∃ bs, encVec encRecType (ktreesMod fs).types = .ok bs ∧ bs.length < 2 ^ 32 := by
  have ht : (ktreesMod fs).types = [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩] := rfl
  rw [ht]
  refine ⟨_, rfl, ?_⟩
  simp [encU, encIntType]

theorem funcSection (fs : List (String × KFn)) (hlen : 5 + 7 * fs.length < 2 ^ 32) :
    ∃ bs, encVec (fun f : Func => pure (encIdx f.type)) (ktreesMod fs).funcs = .ok bs ∧
      bs.length < 2 ^ 32 := by
  have hl : (ktreesMod fs).funcs.length < 2 ^ 32 := by simp [ktreesMod]; omega
  obtain ⟨bs, -, hv, -, lv⟩ := encVec_ok_le (fun f : Func => pure (encIdx f.type)) (fun _ => 5)
    (ktreesMod fs).funcs hl (fun a _ => ⟨_, rfl, encIdx_length_le_five a.type⟩)
  refine ⟨_, hv, ?_⟩
  rw [sum_map_const] at lv
  have : (ktreesMod fs).funcs.length = fs.length := by simp [ktreesMod]
  omega

theorem exportSection (fs : List (String × KFn)) (h : kModExportBound fs < 2 ^ 32) :
    ∃ bs, encVec encExport (ktreesMod fs).exports = .ok bs ∧ bs.length < 2 ^ 32 := by
  have hsum : ((ktreesMod fs).exports.map fun e => xExportEntryBound e.name).sum =
      (fs.map fun p => xExportEntryBound p.1).sum := by
    simp only [ktreesMod, List.map_map]
    rw [show ((fun e : Export => xExportEntryBound e.name) ∘
        fun x : (String × KFn) × Nat => (⟨x.1.1, .func (fidx x.2)⟩ : Export)) =
        (fun p : String × KFn => xExportEntryBound p.1) ∘ Prod.fst from rfl,
      ← List.map_map, List.zipIdx_map_fst]
  have hlen : (ktreesMod fs).exports.length < 2 ^ 32 := by
    have := mul_length_le_sum (fun p : String × KFn => xExportEntryBound p.1) 11
      (fun p => by simp [xExportEntryBound]) fs
    simp only [kModExportBound] at h
    simp [ktreesMod]; omega
  obtain ⟨bs, -, hv, -, lv⟩ := encVec_ok_le encExport (fun e => xExportEntryBound e.name)
    (ktreesMod fs).exports hlen (by
      intro e he
      simp only [ktreesMod, List.mem_map] at he
      obtain ⟨⟨p, i⟩, hp, rfl⟩ := he
      have hpm : p ∈ fs := List.fst_mem_of_mem_zipIdx hp
      have := le_sum_map_of_mem (fun p : String × KFn => xExportEntryBound p.1) hpm
      have h2 : xExportEntryBound p.1 = p.1.utf8ByteSize + 11 := rfl
      simp only [kModExportBound] at h
      exact encExport_func_le p.1 (fidx i) (by omega))
  refine ⟨_, hv, ?_⟩
  rw [hsum] at lv
  simp only [kModExportBound] at h
  omega

theorem codeSection (fs : List (String × KFn)) (h : kModCodeBound fs < 2 ^ 32) :
    ∃ bs, encVec encCode (ktreesMod fs).funcs = .ok bs ∧ bs.length < 2 ^ 32 := by
  have hlen := length_lt_of_code fs h
  simp only [ktreesMod]
  rw [encVec_map]
  obtain ⟨bs, -, hv, -, lv⟩ := encVec_ok_le (encCode ∘ fun p : String × KFn => kfnFunc p.2)
    (fun p => kCodeEntryBound p.2) fs (by omega) (by
      intro p hp
      have := le_sum_map_of_mem (fun p : String × KFn => kCodeEntryBound p.2) hp
      simp only [kModCodeBound] at h
      exact encCode_kfn_le p.2 (by omega))
  refine ⟨_, hv, ?_⟩
  simp only [kModCodeBound] at h
  omega

theorem encode_admitted (fs : List (String × KFn)) :
    ((true && !(ktreesMod fs).data.isEmpty) ||
      (Binary.Core.codesDataIdxs
        ((ktreesMod fs).funcs.map fun f => (f.locals, f.body))).isEmpty)
      = true := by
  refine Bool.or_eq_true_iff.2 (Or.inr ?_)
  simp only [ktreesMod, Binary.Core.codesDataIdxs, Binary.Core.Expr.dataIdxs, List.map_map,
    List.isEmpty_iff, List.flatMap_eq_nil_iff, List.mem_map]
  rintro c ⟨p, -, rfl⟩
  exact List.flatMap_eq_nil_iff.1 (code_dataIdxs p.2.2)

/-! ## The module -/

theorem encodeModule_ok (fs : List (String × KFn)) (hexport : kModExportBound fs < 2 ^ 32)
    (hcode : kModCodeBound fs < 2 ^ 32) : ∃ bs, encodeModule? (ktreesMod fs) = .ok bs := by
  have hlen := length_lt_of_code fs hcode
  obtain ⟨tyb, hty, lty⟩ := typeSection fs
  obtain ⟨fnb, hfn, lfn⟩ := funcSection fs hlen
  obtain ⟨exb, hex, lex⟩ := exportSection fs hexport
  obtain ⟨co, hco, lco⟩ := codeSection fs hcode
  obtain ⟨s1, g1⟩ := encSection_ok_of_lt (n := 1) (c := (ktreesMod fs).types.length) lty
  obtain ⟨s3, g3⟩ := encSection_ok_of_lt (n := 3) (c := (ktreesMod fs).funcs.length) lfn
  obtain ⟨s7, g7⟩ := encSection_ok_of_lt (n := 7) (c := (ktreesMod fs).exports.length) lex
  obtain ⟨s10, g10⟩ := encSection_ok_of_lt (n := 10) (c := (ktreesMod fs).funcs.length) lco
  have him : encVec encImport (ktreesMod fs).imports = .ok (encU 0 ++ []) := rfl
  have hme : encVec encMemory (ktreesMod fs).memories = .ok (encU 0 ++ []) := rfl
  have htg : encVec (fun t : TagType => pure (encTagType t)) (ktreesMod fs).tags =
      .ok (encU 0 ++ []) := rfl
  have hgl : encVec encGlobal (ktreesMod fs).globals = .ok (encU 0 ++ []) := rfl
  have hda : encVec encData (ktreesMod fs).data = .ok (encU 0 ++ []) := rfl
  have hdc : encU32 (ktreesMod fs).data.length = .ok (encU 0) := rfl
  have htb : encVec (encTableWith encExpr) (ktreesMod fs).tables = .ok (encU 0 ++ []) := rfl
  have hel : encVec encElem (ktreesMod fs).elems = .ok (encU 0 ++ []) := rfl
  have g2 : encSection 2 (ktreesMod fs).imports.length (encU 0 ++ []) = .ok [] := rfl
  have g4 : encSection 4 (ktreesMod fs).tables.length (encU 0 ++ []) = .ok [] := rfl
  have g5 : encSection 5 (ktreesMod fs).memories.length (encU 0 ++ []) = .ok [] := rfl
  have g13 : encSection 13 (ktreesMod fs).tags.length (encU 0 ++ []) = .ok [] := rfl
  have g6 : encSection 6 (ktreesMod fs).globals.length (encU 0 ++ []) = .ok [] := rfl
  have g8 : encSection 8 (if (ktreesMod fs).start.isSome then 1 else 0)
      (encStart (ktreesMod fs).start) = .ok [] := rfl
  have g9 : encSection 9 (ktreesMod fs).elems.length (encU 0 ++ []) = .ok [] := rfl
  have g12 : encSection 12 (if (true && !(ktreesMod fs).data.isEmpty) = true then 1 else 0)
      (encU 0) = .ok [] := rfl
  have g11 : encSection 11 (ktreesMod fs).data.length (encU 0 ++ []) = .ok [] := rfl
  unfold encodeModule? encodeModuleWith?
  simp only [encode_admitted fs, ↓reduceIte]
  simp only [hty, him, hfn, hme, htg, hgl, hex, hco, hda, hdc, htb, hel, ok_bind,
    g1, g2, g3, g4, g5, g13, g6, g7, g8, g9, g12, g10, g11]
  exact ⟨_, rfl⟩

/-! ## Bytes -/

theorem withinLocalsLimit (fs : List (String × KFn)) :
    Binary.Core.WithinLocalsLimit (ktreesMod fs) := by
  intro f hf
  simp only [ktreesMod, List.mem_map] at hf
  obtain ⟨p, -, rfl⟩ := hf
  change 0 ≤ Binary.Core.Decode.maxLocals
  decide

theorem decode_of_encoded (fs : List (String × KFn)) {bs : List UInt8}
    (henc : encodeModule? (ktreesMod fs) = .ok bs) :
    Binary.Core.decode? ⟨bs.toArray⟩ = some (ktreesMod fs) :=
  Binary.Core.decode?_encodeModule? henc (withinLocalsLimit fs)

theorem decompileBytes_of_encoded (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) {bs : List UInt8}
    (henc : encodeModule? (ktreesMod fs) = .ok bs) :
    Wax.Full.Decompile.Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ktreesAst fs) :=
  decompileBytes_of_encoded_decompile (decompile_ktreesMod fs hlen hnd hcalls)
    (withinLocalsLimit fs) henc

theorem decompileBytes_of_decode (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) {b : ByteArray}
    (hb : Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs)) :
    Wax.Full.Decompile.Convert.decompileBytes b = .ok (ktreesAst fs) :=
  decompileBytes_of_decode_decompile hb (decompile_ktreesMod fs hlen hnd hcalls)

/-- **Byte compile-back.** -/
theorem bytesRoundTrip (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hexport : kModExportBound fs < 2 ^ 32)
    (hcode : kModCodeBound fs < 2 ^ 32) :
    ∃ bs txt p, encodeModule? (ktreesMod fs) = .ok bs ∧
      Wax.Full.Decompile.Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ktreesAst fs) ∧
      Wax.Full.Render.render (ktreesAst fs) = .ok txt ∧
      Wax.Full.parseString txt = .ok p ∧
      Wax.Full.Decompile.RoundTrip.compileCore p = .ok (ktreesMod fs) := by
  obtain ⟨bs, henc⟩ := encodeModule_ok fs hexport hcode
  obtain ⟨txt, p, hr, hp, hsame⟩ := parseString_render_ktreesAst fs
  refine ⟨bs, txt, p, henc, decompileBytes_of_encoded fs hlen hnd hcalls henc, hr, hp, ?_⟩
  exact compileCore_ktreesAst_of fs hlen.le hnd hcalls
    (fun q hq => by
      have := KTreesLowerBridge.depth_le_elabDepth q.2.2; have := hd q hq
      simp only [Wax.Full.Lower.dispatchFuel]; omega)
    (ktreesElabsTo_of_depth fs hcalls fun q hq => Nat.le_succ_of_le (hd q hq)) p hsame

/-! ## The sample -/

theorem sample_len : ktreesSample.length < 2 ^ 32 := by decide

theorem sample_nodup : (ktreesSample.map Prod.fst).Nodup := by decide

theorem sample_callsOk : callsOk ktreesSample = true := by decide +kernel

theorem sample_depth : ∀ p ∈ ktreesSample, p.2.2.elabDepth ≤ 99998 := by decide +kernel

theorem sample_export : kModExportBound ktreesSample < 2 ^ 32 := by decide +kernel

theorem sample_code : kModCodeBound ktreesSample < 2 ^ 32 := by decide +kernel

theorem sample_encodeModule_toOption :
    (encodeModule? (ktreesMod ktreesSample)).toOption = some ktreesSampleBytes := by
  decide +kernel

theorem sample_encodeModule :
    encodeModule? (ktreesMod ktreesSample) = .ok ktreesSampleBytes := by
  have h := sample_encodeModule_toOption
  cases he : encodeModule? (ktreesMod ktreesSample) with
  | error e => rw [he] at h; cases h
  | ok bs => rw [he] at h; cases h; rfl

/-- The sample's bytes go through decompile, render, parse and `compileCore`, and re-encode to
the same bytes. -/
theorem sample_bytesFixpoint :
    ∃ txt p, Wax.Full.Decompile.Convert.decompileBytes ⟨ktreesSampleBytes.toArray⟩ =
        .ok (ktreesAst ktreesSample) ∧
      Wax.Full.Render.render (ktreesAst ktreesSample) = .ok txt ∧
      Wax.Full.parseString txt = .ok p ∧
      (Wax.Full.Decompile.RoundTrip.compileCore p >>= encodeModule?) = .ok ktreesSampleBytes := by
  obtain ⟨bs, txt, p, he, hdb, hr, hp, hc⟩ :=
    bytesRoundTrip ktreesSample sample_len sample_nodup sample_callsOk sample_depth sample_export
      sample_code
  have hbs : bs = ktreesSampleBytes := by
    rw [sample_encodeModule] at he
    exact (Except.ok.inj he).symm
  subst hbs
  refine ⟨txt, p, hdb, hr, hp, ?_⟩
  rw [hc, ok_bind]
  exact he

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode
