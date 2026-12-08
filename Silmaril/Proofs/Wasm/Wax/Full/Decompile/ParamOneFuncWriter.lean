module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeSound
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTargetValid.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteCompileWat.Thms
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Proofs: the production writer on the one-function model, and its Core grammar

Two halves, then their composition:
* the writer: `Binary.outputBytes (oneFuncOut body) = .ok (frameBytes bb)` when the expression
  writer emits `bb` for `body`. Every fixed section is computed; the `name` payload's writer run
  is checked by the kernel (`kernel_rfl`), since its sort (`List.mergeSort`) is eliminated by
  `simp` first;
* the grammar: `frameBytes bb` is in `Binary.Core.Encodes` at `treeMod .i32 code` when `bb` is in
  `Core.Expr` at `code`. The fixed sections reuse the certified encoder's soundness lemmas on the
  same bytes; the `name` section is a `Customs` entry after the code section. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

section Writer

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

theorem codeBody_eq {body : List BInstr} {bb : List UInt8} (he : Emits (expr body) bb) :
    codeBody { locals := [], body := body } = pure { bytes := #[0] ++ bb.toArray, hints := #[] } := by
  have hv : (vec (fun (x : Nat × BValType) => do u32 x.1 "local count"; valType x.2)
      (coalesceLocals [])).run {} = .ok ((), { bytes := #[0], hints := #[] }) := by
    with_unfolding_all rfl
  have hr : Binary.run (do
      vec (fun (x : Nat × BValType) => do u32 x.1 "local count"; valType x.2)
        (coalesceLocals [])
      expr body) = .ok { bytes := #[0] ++ bb.toArray, hints := #[] } := by
    unfold Binary.run
    rw [StateT.run_bind, hv]
    simp only [bind, Except.bind]
    rw [he]
    rfl
  unfold codeBody sub
  simp only at hr ⊢
  rw [hr]


theorem emits_bytes (l : List UInt8) : Emits (bytes l) l := fun _ => rfl

theorem emits_bind {e₁ e₂ : Enc Unit} {b₁ b₂ : List UInt8} (h₁ : Emits e₁ b₁) (h₂ : Emits e₂ b₂) :
    Emits (do e₁; e₂) (b₁ ++ b₂) := by
  intro s
  rw [StateT.run_bind, h₁ s]
  simp only [bind, Except.bind]
  rw [h₂]
  simp [Array.append_assoc]

theorem emits_u32 {n : Nat} (w : String) (h : n < 2 ^ 32) : Emits (Binary.u32 n w) (uleb n) := by
  intro s
  have h' : n < 4294967296 := h
  simp only [Binary.u32, u32?, h', ↓reduceIte]
  rfl

theorem sub_run {e : Enc Unit} {o : Out} (h : Binary.run e = .ok o) (s : Out) :
    (sub e).run s = .ok (o, s) := by
  unfold sub; rw [h]; rfl

theorem run_bind_sub {e : Enc Unit} {k : Out → Enc Unit} {o : Out} (h : Binary.run e = .ok o)
    (s : Out) : (sub e >>= k).run s = (k o).run s := by
  rw [StateT.run_bind, sub_run h s]; rfl

theorem emits_sect {id : Nat} {content : Enc Unit} {o : Out} (h : Binary.run content = .ok o)
    (hs : o.bytes.size < 2 ^ 32) :
    Emits (sect id content) ([id.toUInt8] ++ uleb o.bytes.size ++ o.bytes.toList) := by
  intro s
  unfold sect
  rw [StateT.run_bind, sub_run h s]
  simp only [bind, Except.bind]
  exact emits_bind (emits_bind (emits_bytes _) (emits_u32 _ hs)) (emits_bytes _) s

theorem uleb_one : uleb 1 = [1] := by rw [uleb]; rfl

theorem emits_vec_one {f : Out → Enc Unit} {x : Out} {b : List UInt8} (h : Emits (f x) b) :
    Emits (Binary.vec f [x]) ([1] ++ b) := by
  intro s
  have hv : Binary.vec f [x] = (do Binary.u32 1 "vector length"; f x; pure ()) := rfl
  rw [hv, StateT.run_bind, emits_u32 _ (by decide) s]
  simp only [bind, Except.bind]
  show (f x >>= fun _ => pure ()).run _ = _
  rw [StateT.run_bind, h]
  simp only [bind, Except.bind, uleb_one]
  show Except.ok ((), _) = _
  simp

theorem emits_codeSec {bb : List UInt8} (hlen : (codeContent bb).length < 2 ^ 32) :
    Emits (sect 10 (Binary.vec (fun (o : Out) => do Binary.u32 o.bytes.size "body size"; bytes o.bytes.toList)
      [{ bytes := (0 :: bb).toArray }]))
      ([10] ++ uleb (codeContent bb).length ++ codeContent bb) := by
  have hb : bb.length + 1 < 2 ^ 32 := by simp [codeContent] at hlen; omega
  have hv : Emits (Binary.vec (fun (o : Out) => do Binary.u32 o.bytes.size "body size"; bytes o.bytes.toList)
      [{ bytes := (0 :: bb).toArray }]) (codeContent bb) := by
    have := emits_vec_one (f := fun (o : Out) => do Binary.u32 o.bytes.size "body size"; bytes o.bytes.toList)
      (x := { bytes := (0 :: bb).toArray })
      (emits_bind (emits_u32 "body size" (by simpa using hb)) (emits_bytes _))
    simpa [codeContent, uleb_one] using this
  have hr : Binary.run (Binary.vec (fun (o : Out) => do Binary.u32 o.bytes.size "body size"; bytes o.bytes.toList)
      [{ bytes := (0 :: bb).toArray }]) = .ok { bytes := (codeContent bb).toArray } := by
    unfold Binary.run; rw [hv]; simp; rfl
  have := emits_sect (id := 10) hr (by simpa using hlen)
  simpa using this

theorem uleb_lt {n : Nat} (h : n < 128) : uleb n = [n.toUInt8] := by
  rw [uleb]; simp [h]

theorem emits_typeSec : Emits (sect 1 (Binary.vec Binary.recType [#[(none, runSub)]]))
    [1, 7, 1, 96, 2, 127, 127, 1, 127] := by
  have hr : Binary.run (Binary.vec Binary.recType [#[(none, runSub)]]) =
      .ok { bytes := #[1, 96, 2, 127, 127, 1, 127] } := by with_unfolding_all rfl
  have := emits_sect (id := 1) hr (by decide)
  rwa [show (#[1, 96, 2, 127, 127, 1, 127] : Array UInt8).size = 7 from rfl, uleb_lt (by decide)] at this

theorem emits_funcSec : Emits (sect 3 (Binary.vec (fun x => sIdx x "type index") [0])) [3, 2, 1, 0] := by
  have hr : Binary.run (Binary.vec (fun x => sIdx x "type index") [0]) =
      .ok { bytes := #[1, 0] } := by with_unfolding_all rfl
  have := emits_sect (id := 3) hr (by decide)
  rwa [show (#[1, 0] : Array UInt8).size = 2 from rfl, uleb_lt (by decide)] at this

theorem emits_exportSec : Emits (sect 7 (Binary.vec (fun (e : Export) => do
      Binary.name e.name; byte (externKindByte e.kind); sIdx e.index "export index")
      [{ name := "run", kind := ExternKind.func, index := 0 }])) [7, 7, 1, 3, 114, 117, 110, 0, 0] := by
  have hr : Binary.run (Binary.vec (fun (e : Export) => do
      Binary.name e.name; byte (externKindByte e.kind); sIdx e.index "export index")
      [{ name := "run", kind := ExternKind.func, index := 0 }]) =
      .ok { bytes := #[1, 3, 114, 117, 110, 0, 0] } := by with_unfolding_all rfl
  have := emits_sect (id := 7) hr (by decide)
  rwa [show (#[1, 3, 114, 117, 110, 0, 0] : Array UInt8).size = 7 from rfl, uleb_lt (by decide)] at this

theorem emits_nameSec : Emits (nameSection oneFuncNames true) nameSecBytes := by
  intro s
  have h1 : (nameSection oneFuncNames true).run s =
      (customSection "name" (bytes nameMapBytes)).run s := by
    simp only [nameSection, oneFuncNames, nameSubsection, indirectNameSubsection, Binary.vec,
      List.forM, sortedNames, List.mergeSort_singleton, List.mergeSort_pair, sortedNames.dup,
      List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte, pure_bind,
      Bool.or_false, decide_true, Nat.reduceBEq, Nat.zero_le]
    refine (run_bind_sub (o := { bytes := nameMapBytes.toArray }) ?hrun s).trans ?_
    · kernel_rfl
    · rfl
  rw [h1]
  have hr : Binary.run (do Binary.name "name"; bytes nameMapBytes) =
      .ok { bytes := ([4, 110, 97, 109, 101] ++ nameMapBytes).toArray } := by with_unfolding_all rfl
  have := emits_sect (id := 0) hr (by decide)
  have hsz : (List.toArray ([4, 110, 97, 109, 101] ++ nameMapBytes)).size = 36 := rfl
  rw [hsz] at this
  rw [uleb_lt (by decide)] at this
  exact this s

theorem outputBytes_oneFuncOut {body : List BInstr} {bb : List UInt8} (he : Emits (expr body) bb)
    (hh : hasHints body = false) (ha : attachHints [] body = .ok body)
    (hlen : (codeContent bb).length < 2 ^ 32) :
    outputBytes (oneFuncOut body) = .ok ⟨(frameBytes bb).toArray⟩ := by
  have e0 := emits_bytes [0, 97, 115, 109, 1, 0, 0, 0]
  have e1 := emits_typeSec
  have e3 := emits_funcSec
  have e7 := emits_exportSec
  have e10 := emits_codeSec hlen
  have en := emits_nameSec
  unfold Emits at e0 e1 e3 e7 e10 en
  unfold outputBytes Binary.run output
  simp [oneFuncOut, oneFuncPayload, hh, ha, codeBody_eq he, codeMetadataSection, hintPayloads,
    e0, e1, e3, e7, e10, en, frameBytes, headBytes, nameSecBytes]
  simp only [bind, Except.bind, Except.map, Except.ok.injEq, ByteArray.mk.injEq]
  apply Array.ext'
  simp

end Writer

section Grammar

open Silmaril.Wasm Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter
open Silmaril.Wasm.Wax.Full.Binary (uleb)

theorem hty : encVec encRecType (treeMod .i32 []).types = .ok [1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F] := by
  simp [treeMod, encVec, encList, encRecType, encSubType, encCompType,
    encFuncType, encValType, encIntType, encU32, encU]
  rfl

theorem encU_small : encU 0 = [0] ∧ encU 1 = [1] ∧ encU 2 = [2] ∧ encU 3 = [3] ∧
    encU 4 = [4] ∧ encU 7 = [7] ∧ encU 36 = [36] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem hs1 : encSection 1 1 [1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F] =
    .ok [1, 7, 1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F] := by
  unfold encSection
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
  split
  · simp only [Except.bind, Except.pure, bind, pure]
    change Except.ok ([1] ++ encU 7 ++ [1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F]) =
      Except.ok [1, 7, 1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F]
    rw [encU_small.2.2.2.2.2.1]
    rfl
  · rename_i h
    exact absurd (by decide) h

theorem hfn : encVec (fun f : Func => pure (encIdx f.type)) (treeMod .i32 []).funcs = .ok [1, 0] := by
  have h1 : encU32 1 = .ok (encU 1) := by unfold encU32; rfl
  simp only [treeMod, encVec, encList, encIdx, List.length_cons,
    List.length_nil, Except.bind, Except.pure, bind, pure, h1]
  simp [Idx.toNat, encU_small.1, encU_small.2.1]

theorem hs3 : encSection 3 1 [1, 0] = .ok [3, 2, 1, 0] := by
  unfold encSection
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
  split
  · simp only [Except.bind, Except.pure, bind, pure]
    change Except.ok ([3] ++ encU 2 ++ [1, 0]) = Except.ok [3, 2, 1, 0]
    rw [encU_small.2.2.1]
    rfl
  · rename_i h
    exact absurd (by decide) h

theorem hex : encVec encExport (treeMod .i32 []).exports = .ok [1, 3, 114, 117, 110, 0, 0] := by
  have hr : "run".toUTF8.data.toList = [114, 117, 110] := by
    with_unfolding_all decide
  have h1 : encU32 1 = .ok (encU 1) := by unfold encU32; rfl
  have h3 : encU32 3 = .ok (encU 3) := by unfold encU32; rfl
  simp only [treeMod, encVec, encList, encExport, encName, encIdx,
    List.length_cons, List.length_nil, Except.bind, Except.pure, bind, pure]
  rw [hr, h1]
  have hrun : ([114, 117, 110] : List UInt8).length = 3 := by decide
  rw [hrun, h3]
  simp only [Except.ok.injEq]
  rw [encU.eq_1]
  simp [encU, Idx.toNat]

theorem hs7 : encSection 7 1 [1, 3, 114, 117, 110, 0, 0] =
    .ok [7, 7, 1, 3, 114, 117, 110, 0, 0] := by
  unfold encSection
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
  split
  · simp only [Except.bind, Except.pure, bind, pure]
    change Except.ok ([7] ++ encU 7 ++ [1, 3, 114, 117, 110, 0, 0]) =
      Except.ok [7, 7, 1, 3, 114, 117, 110, 0, 0]
    rw [encU_small.2.2.2.2.2.1]
    rfl
  · rename_i h
    exact absurd (by decide) h

theorem name_name : Name [4, 110, 97, 109, 101] "name" := by
  have hr : "name".toUTF8.data.toList = [110, 97, 109, 101] := by
    with_unfolding_all decide
  have h4 : encU32 4 = .ok (encU 4) := by unfold encU32; rfl
  apply encName_sound
  simp only [encName, Except.bind, Except.pure, bind, pure]
  rw [hr]
  have hl : ([110, 97, 109, 101] : List UInt8).length = 4 := by decide
  rw [hl, h4, encU_small.2.2.2.2.1]
  rfl

theorem encSection_zero {n : UInt8} {body : List UInt8} : encSection n 0 body = .ok [] := by
  unfold encSection; simp; rfl

theorem empty_section {α : Type} {G : Bytes → List α → Prop} {n : UInt8} :
    Section n G [] [] :=
  encSection_sound (count := 0) (body := []) (fun h => (h rfl).elim) (fun _ => rfl)
    encSection_zero

theorem u32_36 : U32 [36] 36 := encU_small.2.2.2.2.2.2 ▸ encU_sound (by decide)

theorem u32_0 : U32 [0] 0 := encU_small.1 ▸ encU_sound (by decide)

theorem u32_1 : U32 [1] 1 := encU_small.2.1 ▸ encU_sound (by decide)

theorem name_custom : Customs nameSecBytes := by
  have hc := Custom.mk (bn := [4, 110, 97, 109, 101]) (nm := "name")
    [1, 6, 1, 0, 3, 102, 95, 48, 2, 13, 1, 0, 2, 0, 3, 120, 95, 48,
     1, 3, 120, 95, 49, 4, 6, 1, 0, 3, 116, 95, 48] name_name
  have hs := Section.mk (N := 0) (lb := [36]) (len := 36)
    u32_36 rfl hc
  have h := Customs.cons ⟨_, hs⟩ Customs.nil
  simpa [nameSecBytes, nameMapBytes] using h

/-- **The frame in the Core grammar**, custom `name` section included. -/
theorem frame_encodes {bb : List UInt8} {code : Silmaril.Wasm.Expr} (hg : Core.Expr Forms.all bb code)
    (hd : Core.Expr.dataIdxs code = []) (hlen : (codeContent bb).length < 2 ^ 32) :
    Encodes (frameBytes bb) (treeMod .i32 code) := by
  have hTy : TypeSec Forms.all [1, 7, 1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F] (treeMod .i32 code).types :=
    encSection_sound (fun _ => encVec_sound_id (fun _ _ _ hr => encRecType_sound hr) hty)
      (fun h0 => absurd h0 (by decide)) hs1
  have hFn : FuncSec [3, 2, 1, 0] ((treeMod .i32 code).funcs.map fun f => f.type) :=
    encSection_sound
      (fun _ => encVec_sound (g := fun f => f.type)
        (fun f _ b hb => by cases Except.ok.inj hb; exact encIdx_sound f.type) hfn)
      (fun h0 => absurd h0 (by decide)) hs3
  have hEx : ExportSec [7, 7, 1, 3, 114, 117, 110, 0, 0] (treeMod .i32 code).exports :=
    encSection_sound (fun _ => encVec_sound_id (fun _ _ _ he => encExport_sound he) hex)
      (fun h0 => absurd h0 (by decide)) hs7
  have hbl : bb.length + 1 < 2 ^ 32 := by
    simp [codeContent] at hlen; omega
  have hFunc : Func Forms.all ([0] ++ bb) (([] : List (List ValType)).flatten, code) :=
    Core.Func.mk (Vec.mk (n := [0]) (b := []) u32_0 Seq.nil) hg (by simp)
  have hCode : Code Forms.all (uleb (bb.length + 1) ++ ([0] ++ bb)) ([], code) :=
    Code.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hbl) (by simp) hFunc
  have hseq : Seq (Code Forms.all) (uleb (bb.length + 1) ++ ([0] ++ bb) ++ []) [([], code)] :=
    Seq.cons hCode Seq.nil
  rw [List.append_nil] at hseq
  have hcc : codeContent bb = [1] ++ (uleb (bb.length + 1) ++ ([0] ++ bb)) := by
    simp [codeContent]
  have hCo : CodeSec Forms.all ([10] ++ uleb (codeContent bb).length ++ codeContent bb)
      [([], code)] := by
    refine Section.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hlen) rfl ?_
    rw [hcc]
    exact Vec.mk (n := [1]) u32_1 hseq
  have hM := Core.Module.mk (F := Forms.all) Customs.nil hTy Customs.nil
    (empty_section (G := Vec (Core.Import Forms.all))) Customs.nil hFn
    Customs.nil (empty_section (G := Vec (Core.Table Forms.all))) Customs.nil
    (empty_section (G := Vec (Core.Mem Forms.all))) Customs.nil TagSec.absent
    Customs.nil (empty_section (G := Vec (Core.Global Forms.all))) Customs.nil hEx
    Customs.nil (startSec_sound (st := none) encSection_zero) Customs.nil
    (empty_section (G := Vec (Core.Elem Forms.all))) Customs.nil DataCntSec.absent
    Customs.nil hCo Customs.nil (empty_section (G := Vec (Core.Data Forms.all))) name_custom
    (fun n hn => by cases hn) (Or.inr (by simp [codesDataIdxs, hd])) (by simp [treeMod])
  convert hM using 1
  · simp [frameBytes, headBytes, magic, version]
  · simp [treeMod, zipFuncs]

/-- The certified Core decoder reads the frame back as exactly `treeMod .i32 code`. -/
theorem decode_frame {bb : List UInt8} {code : Silmaril.Wasm.Expr} (hg : Core.Expr Forms.all bb code)
    (hd : Core.Expr.dataIdxs code = []) (hlen : (codeContent bb).length < 2 ^ 32) :
    Decode.decodeModule ⟨(frameBytes bb).toArray⟩ = .ok (treeMod .i32 code) :=
  Decode.decodeModule_complete (frame_encodes hg hd hlen) (by
    intro f hf; simp [treeMod] at hf; subst hf; simp)

end Grammar

section Ite

open Silmaril.Wasm Silmaril.Wasm.Binary.Core Silmaril.Wasm.Wax.Full.Decompile.Param

theorem dataIdxs_bt : ∀ e : BTree, Expr.dataIdxs (e.toE .i32).code = []
  | .local k => by simp [BTree.toE, ETree.code, Expr.dataIdxs, Instr.dataIdxs]
  | .bin o a b => by
    have ha := dataIdxs_bt a; have hb := dataIdxs_bt b
    simp only [Expr.dataIdxs] at ha hb ⊢
    simp [BTree.toE, ETree.code, ha, hb, Instr.dataIdxs]
  | .blk e => by
    have he := dataIdxs_bt e
    simp only [Expr.dataIdxs, List.flatMap_eq_nil_iff] at he
    simp only [BTree.toE, ETree.code]
    simp [Expr.dataIdxs, Instr.dataIdxs]
    exact he

theorem dataIdxs_ite (c a b : BTree) : Expr.dataIdxs (iteTopCode .i32 c a b) = [] := by
  have hc := dataIdxs_bt c; have ha := dataIdxs_bt a; have hb := dataIdxs_bt b
  simp only [iteTopCode, Expr.dataIdxs] at *
  simp [hc, Instr.dataIdxs, ha, hb]

end Ite

section ItBody

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

theorem preorderList_append {R : Spelling} : ∀ (l₁ l₂ : List (Instr R)),
    preorderList (l₁ ++ l₂) = preorderList l₁ ++ preorderList l₂
  | [], _ => rfl
  | i :: is, l₂ => by simp [preorderList, preorderList_append is l₂]

theorem hasHints_append (l₁ l₂ : List BInstr) :
    Binary.hasHints (l₁ ++ l₂) = (Binary.hasHints l₁ || Binary.hasHints l₂) := by
  simp only [Binary.hasHints, preorderList_append, List.any_append]

theorem hasHints_bcode32 : ∀ e : BTree, Binary.hasHints e.bcode32 = false
  | .local k => by simp [BTree.bcode32, Binary.hasHints, preorderList, Instr.preorder]
  | .bin o a b => by
    simp only [BTree.bcode32, hasHints_append, hasHints_bcode32 a, hasHints_bcode32 b]
    simp [Binary.hasHints, preorderList, Instr.preorder]
  | .blk e => by
    have h := hasHints_bcode32 e
    simp only [Binary.hasHints] at h
    simp [BTree.bcode32, Binary.hasHints, preorderList, Instr.preorder, h]

theorem hasHints_itBcode (c a b : BTree) : Binary.hasHints (itBcode c a b) = false := by
  have hc := hasHints_bcode32 c; have ha := hasHints_bcode32 a; have hb := hasHints_bcode32 b
  unfold itBcode
  rw [hasHints_append, hc]
  simp only [Binary.hasHints] at ha hb
  simp [Binary.hasHints, preorderList, Instr.preorder, ha, hb]

theorem attachList_append (hs : List (Nat × Hints Nat)) : ∀ (l₁ l₂ : List BInstr) (n : Nat),
    (attachList hs (l₁ ++ l₂) n).1 =
      (attachList hs l₁ n).1 ++ (attachList hs l₂ (attachList hs l₁ n).2).1
  | [], _, _ => by simp [attachList]
  | i :: is, l₂, n => by
    simp only [List.cons_append, attachList]
    simp [attachList_append hs is l₂]

theorem attach_bcode32 : ∀ (e : BTree) (n : Nat), (attachList [] e.bcode32 n).1 = e.bcode32
  | .local k, n => by simp [BTree.bcode32, attachList, attachInstr, hintAt]
  | .bin o a b, n => by
    simp only [BTree.bcode32, attachList_append, attach_bcode32 a, attach_bcode32 b]
    simp [attachList, attachInstr, hintAt]
  | .blk e, n => by
    simp [BTree.bcode32, attachList, attachInstr, hintAt, attach_bcode32 e]

theorem attachHints_itBcode (c a b : BTree) : attachHints [] (itBcode c a b) = .ok (itBcode c a b) := by
  unfold attachHints itBcode
  have h : (attachList [] (c.bcode32 ++ [.if () (some (.valType .i32)) a.bcode32 b.bcode32]) 0).1 =
      c.bcode32 ++ [.if () (some (.valType .i32)) a.bcode32 b.bcode32] := by
    rw [attachList_append, attach_bcode32]
    simp [attachList, attachInstr, hintAt, attach_bcode32]
  simp [h]

theorem fits_append : ∀ {l₁ l₂ : List BInstr}, Binary.Decode.Fits.instrs l₁ →
    Binary.Decode.Fits.instrs l₂ → Binary.Decode.Fits.instrs (l₁ ++ l₂)
  | [], _, _, h => h
  | _ :: _, _, ⟨h₁, h₂⟩, h => ⟨h₁, fits_append h₂ h⟩

theorem fits_bcode32 : ∀ e : BTree, Binary.Decode.Fits.instrs e.bcode32
  | .local k => by simp [BTree.bcode32, Binary.Decode.Fits.instrs, Binary.Decode.Fits.instr]; omega
  | .bin o a b => by
    simp only [BTree.bcode32]
    exact fits_append (fits_append (fits_bcode32 a) (fits_bcode32 b))
      (by simp [Binary.Decode.Fits.instrs, Binary.Decode.Fits.instr])
  | .blk e => by
    simp [BTree.bcode32, Binary.Decode.Fits.instrs, Binary.Decode.Fits.instr,
      Binary.Decode.Fits.blockType, Binary.Decode.Fits.valType, fits_bcode32 e]

theorem fits_itBcode (c a b : BTree) : Binary.Decode.Fits.instrs (itBcode c a b) :=
  fits_append (fits_bcode32 c)
    (by simp [Binary.Decode.Fits.instrs, Binary.Decode.Fits.instr, Binary.Decode.Fits.blockType,
      Binary.Decode.Fits.valType, fits_bcode32 a, fits_bcode32 b])

theorem emits_byte (n : Nat) : Binary.Decode.Emits (Binary.byte n) [n.toUInt8] := fun _ => rfl

theorem emits_pure : Binary.Decode.Emits (pure () : Binary.Enc Unit) [] := fun s => by simp; rfl

theorem emits_instrs_nil : Binary.Decode.Emits (Binary.instrs []) [] := by
  rw [Binary.instrs]; exact emits_pure

theorem emits_instrs_cons {i : BInstr} {l : List BInstr} {b₁ b₂ : List UInt8}
    (h₁ : Binary.Decode.Emits (Binary.instr i) b₁) (h₂ : Binary.Decode.Emits (Binary.instrs l) b₂) :
    Binary.Decode.Emits (Binary.instrs (i :: l)) (b₁ ++ b₂) := by
  rw [Binary.instrs]; exact emits_bind h₁ h₂

theorem emits_det {e : Binary.Enc Unit} {b₁ b₂ : List UInt8} (h₁ : Binary.Decode.Emits e b₁)
    (h₂ : Binary.Decode.Emits e b₂) : b₁ = b₂ := by
  have := (h₁ {}).symm.trans (h₂ {})
  simpa using this

theorem emits_localGet (k : Fin 2) :
    Binary.Decode.Emits (Binary.instr (.localGet k.val)) [0x20, k.val.toUInt8] := by
  have hk : k.val < 128 := by omega
  have hu : Binary.uleb k.val = [k.val.toUInt8] := by rw [Binary.uleb]; simp [hk]
  have hu32 := emits_u32 (n := k.val)
    "local index" (by omega)
  rw [hu] at hu32
  simp only [Binary.instr]
  exact emits_bind (emits_byte 0x20) hu32

theorem emits_binOp (o : Silmaril.Wasm.IntBinOp) :
    Binary.Decode.Emits (Binary.instr (.binOp (tnum .i32 o)))
      [(Binary.binOpCode (tnum .i32 o)).toUInt8] := by
  simp only [Binary.instr]; exact emits_bytes _

theorem emits_block {body : List BInstr} {bb : List UInt8}
    (h : Binary.Decode.Emits (Binary.instrs body) bb) :
    Binary.Decode.Emits (Binary.instr (.block () (some (.valType .i32)) body))
      ([0x02, 0x7F] ++ bb ++ [0x0B]) := by
  simp only [Binary.instr, Binary.blockType, Binary.valType]
  have := emits_bind (emits_byte 0x02) (emits_bind (emits_byte 0x7F)
    (emits_bind h (emits_byte 0x0B)))
  simpa using this

theorem emits_bcode32_app : ∀ (e : BTree) {l : List BInstr} {bl : List UInt8},
    Binary.Decode.Emits (Binary.instrs l) bl →
    Binary.Decode.Emits (Binary.instrs (e.bcode32 ++ l)) (wbytes32 e ++ bl)
  | .local k, l, bl, h => by
    simp only [BTree.bcode32, wbytes32, List.cons_append, List.nil_append]
    simpa using emits_instrs_cons (emits_localGet k) h
  | .bin o a b, l, bl, h => by
    simp only [BTree.bcode32, wbytes32, List.append_assoc]
    have h1 := emits_instrs_cons (emits_binOp o) h
    have h2 := emits_bcode32_app b h1
    have h3 := emits_bcode32_app a h2
    simpa [List.append_assoc] using h3
  | .blk e, l, bl, h => by
    simp only [BTree.bcode32, wbytes32, List.cons_append, List.nil_append]
    have hb := emits_bcode32_app e emits_instrs_nil
    simp only [List.append_nil] at hb
    simpa [List.append_assoc] using emits_instrs_cons (emits_block hb) h

theorem bcode32_ne : ∀ e : BTree, e.bcode32.isEmpty = false
  | .local _ => rfl
  | .bin o a b => by simp [BTree.bcode32]
  | .blk _ => rfl

theorem emits_if {t e : List BInstr} {bt be : List UInt8}
    (ht : Binary.Decode.Emits (Binary.instrs t) bt) (he : Binary.Decode.Emits (Binary.instrs e) be)
    (hne : e.isEmpty = false) :
    Binary.Decode.Emits (Binary.instr (.if () (some (.valType .i32)) t e))
      ([0x04, 0x7F] ++ bt ++ [0x05] ++ be ++ [0x0B]) := by
  simp only [Binary.instr, Binary.blockType, Binary.valType, hne]
  have := emits_bind (emits_byte 0x04) (emits_bind (emits_byte 0x7F) (emits_bind ht
    (emits_bind (emits_bind (emits_byte 0x05) he) (emits_byte 0x0B))))
  simpa using this

theorem emits_localGet_lt {k : Nat} (hk : k < 128) :
    Binary.Decode.Emits (Binary.instr (.localGet k)) [0x20, k.toUInt8] := by
  have hu : Binary.uleb k = [k.toUInt8] := by rw [Binary.uleb]; simp [hk]
  have hu32 := emits_u32 (n := k) "local index" (by omega)
  rw [hu] at hu32
  simp only [Binary.instr]
  exact emits_bind (emits_byte 0x20) hu32

theorem emits_expr {l : List BInstr} {b : List UInt8}
    (h : Binary.Decode.Emits (Binary.instrs l) b) :
    Binary.Decode.Emits (Binary.expr l) (b ++ [0x0B]) := by
  unfold Binary.expr; exact emits_bind h (emits_byte 0x0B)

theorem instrs_append_eq : ∀ (l₁ l₂ : List BInstr),
    Binary.instrs (l₁ ++ l₂) = (do Binary.instrs l₁; Binary.instrs l₂)
  | [], l₂ => by rw [List.nil_append, Binary.instrs, pure_bind]
  | i :: is, l₂ => by
    rw [List.cons_append, Binary.instrs, Binary.instrs, instrs_append_eq is l₂, bind_assoc]

theorem emits_instrs_append {l₁ l₂ : List BInstr} {b₁ b₂ : List UInt8}
    (h₁ : Binary.Decode.Emits (Binary.instrs l₁) b₁) (h₂ : Binary.Decode.Emits (Binary.instrs l₂) b₂) :
    Binary.Decode.Emits (Binary.instrs (l₁ ++ l₂)) (b₁ ++ b₂) := by
  rw [instrs_append_eq]; exact emits_bind h₁ h₂

theorem emits_itBcode (c a b : BTree) :
    Binary.Decode.Emits (Binary.expr (itBcode c a b)) (itBodyBytes c a b) := by
  have ha := emits_bcode32_app a emits_instrs_nil
  have hb := emits_bcode32_app b emits_instrs_nil
  simp only [List.append_nil] at ha hb
  have hi := emits_instrs_cons (emits_if ha hb (bcode32_ne b)) emits_instrs_nil
  have hc := emits_bcode32_app c hi
  have := emits_bind hc (emits_byte 0x0B)
  unfold Binary.expr itBcode
  simpa [itBodyBytes, List.append_assoc] using this

theorem wbytes32_length : ∀ e : BTree, (wbytes32 e).length = wlen32 e
  | .local _ => rfl
  | .bin o a b => by simp [wbytes32, wlen32, wbytes32_length a, wbytes32_length b]; omega
  | .blk e => by simp [wbytes32, wlen32, wbytes32_length e]

theorem itBodyBytes_length (c a b : BTree) :
    (itBodyBytes c a b).length = wlen32 c + wlen32 a + wlen32 b + 5 := by
  simp [itBodyBytes, wbytes32_length]; omega

theorem uleb_length_le : ∀ (k n : Nat), n < 128 ^ (k + 1) → (Binary.uleb n).length ≤ k + 1
  | 0, n, h => by rw [Binary.uleb]; simp at h; simp [h]
  | k + 1, n, h => by
    rw [Binary.uleb]
    split
    · simp
    · have := uleb_length_le k (n / 128) (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ] at h; exact h)
      simp; omega

theorem codeContent_length_lt {bb : List UInt8} (h : bb.length + 7 < 2 ^ 32) :
    (codeContent bb).length < 2 ^ 32 := by
  have := uleb_length_le 4 (bb.length + 1) (by norm_num at h ⊢; omega)
  simp [codeContent]; omega

end ItBody

section BodyGrammar

/-! The body's bytes in the Core grammar, for this model only: an induction on the trees over
the Core grammar's constructors (`local.get`, `block`, `if … else …`, sequences). The `i32`
operator opcodes come from the bridge's merged `binOp_encodes`. -/

open Silmaril.Wasm Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

theorem instrs_append {F : Forms} : ∀ {b₁ b₂ : Bytes} {is₁ is₂ : List Instr},
    Instrs F b₁ is₁ → Instrs F b₂ is₂ → Instrs F (b₁ ++ b₂) (is₁ ++ is₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h hs, h₂ => by
    rw [List.append_assoc]; exact .cons h (instrs_append hs h₂)

theorem localGet_gram (k : Fin 2) :
    Core.Instr Forms.all [0x20, k.val.toUInt8] (.localGet ⟨Wax.Full.Decompile.Convert.idx k.val⟩) := by
  have hu : U32 [k.val.toUInt8] k.val := by
    have h := Wax.Full.Bridge.uleb_U32 (n := k.val) (by omega)
    have he : Wax.Full.Binary.uleb k.val = [k.val.toUInt8] := by
      have hk : k.val < 128 := by omega
      rw [Wax.Full.Binary.uleb]; simp [hk]
    rwa [he] at h
  have : (⟨Wax.Full.Decompile.Convert.idx k.val⟩ : LocalIdx).toNat = k.val := by
    rcases k with ⟨_ | _ | _, hk⟩ <;> first | rfl | omega
  refine Core.Instr.localGet (b := [k.val.toUInt8]) ?_
  unfold Index; rw [this]; exact hu

theorem localGet_gram_lt {F : Forms} {k : Nat} (hk : k < 128) :
    Core.Instr F [0x20, k.toUInt8] (.localGet ⟨Wax.Full.Decompile.Convert.idx k⟩) := by
  have hu : U32 [k.toUInt8] k := by
    have h := Wax.Full.Bridge.uleb_U32 (n := k) (by omega)
    have he : Wax.Full.Binary.uleb k = [k.toUInt8] := by
      rw [Wax.Full.Binary.uleb]; simp [hk]
    rwa [he] at h
  have : (⟨Wax.Full.Decompile.Convert.idx k⟩ : LocalIdx).toNat = k := by
    show k % 2 ^ 32 = k; omega
  refine Core.Instr.localGet (b := [k.toUInt8]) ?_
  unfold Index; rw [this]; exact hu

theorem binOp_gram_all {F : Forms} (o : IntBinOp) :
    Core.Instr F [(Wax.Full.Binary.binOpCode (tnum .i32 o)).toUInt8] (.intBinOp .i32 o) := by
  have h := Wax.Full.Bridge.binOp_encodes (F := F) (op := tnum .i32 o)
    (bs := [(Wax.Full.Binary.binOpCode (tnum .i32 o)).toUInt8]) (by rfl)
  have hc : Wax.Full.Bridge.toCoreBinOp (tnum .i32 o) = .intBinOp .i32 o := by
    cases o <;> first | rfl | (rename_i s; cases s <;> rfl)
  rwa [hc] at h

theorem binOp_gram (o : IntBinOp) :
    Core.Instr Forms.all [(Wax.Full.Binary.binOpCode (tnum .i32 o)).toUInt8] (.intBinOp .i32 o) := by
  have h := Wax.Full.Bridge.binOp_encodes (F := Forms.all) (op := tnum .i32 o)
    (bs := [(Wax.Full.Binary.binOpCode (tnum .i32 o)).toUInt8]) (by rfl)
  have hc : Wax.Full.Bridge.toCoreBinOp (tnum .i32 o) = .intBinOp .i32 o := by
    cases o <;> first | rfl | (rename_i s; cases s <;> rfl)
  rwa [hc] at h

theorem i32_bt : Core.BlockType Forms.all [0x7F] (.value (.num (.int .i32))) :=
  .value (.num .i32)

theorem gram_app : ∀ (e : BTree) {bl : Bytes} {l : List Instr}, Instrs Forms.all bl l →
    Instrs Forms.all (wbytes32 e ++ bl) ((e.toE .i32).code ++ l)
  | .local k, bl, l, h => by
    simpa [wbytes32, BTree.toE, Wax.Full.Decompile.Param.ETree.code] using
      (Instrs.cons (localGet_gram k) h)
  | .bin o a b, bl, l, h => by
    have h1 := Instrs.cons (binOp_gram o) h
    have h2 := gram_app b h1
    have h3 := gram_app a h2
    simpa [wbytes32, BTree.toE, Wax.Full.Decompile.Param.ETree.code, List.append_assoc] using h3
  | .blk e, bl, l, h => by
    have hb := gram_app e (Instrs.nil (F := Forms.all))
    simp only [List.append_nil] at hb
    simpa [wbytes32, BTree.toE, Wax.Full.Decompile.Param.ETree.code, List.append_assoc] using
      (Instrs.cons (Core.Instr.block i32_bt hb) h)

theorem itBodyBytes_grammar (c a b : BTree) :
    Core.Expr Forms.all (itBodyBytes c a b) (iteTopCode .i32 c a b) := by
  have ha := gram_app a (Instrs.nil (F := Forms.all)); simp only [List.append_nil] at ha
  have hb := gram_app b (Instrs.nil (F := Forms.all)); simp only [List.append_nil] at hb
  have hi := Instrs.cons (Core.Instr.ifElse i32_bt ha hb) (Instrs.nil (F := Forms.all))
  have hc := gram_app c hi
  have he := Core.Expr.mk hc
  simpa [itBodyBytes, iteTopCode, List.append_assoc] using he

end BodyGrammar

section MemWriter

/-! The writer with one memory (memory32 profile). -/

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

theorem emits_pure' : Emits (pure () : Enc Unit) [] := fun s => by simp; rfl

theorem emits_vec_single {α : Type} {f : α → Enc Unit} {x : α} {b : List UInt8}
    (h : Emits (f x) b) :
    Emits (Binary.vec f [x]) ([1] ++ b) := by
  intro s
  have hv : Binary.vec f [x] = (do Binary.u32 1 "vector length"; f x; pure ()) := rfl
  rw [hv, StateT.run_bind, emits_u32 _ (by decide) s]
  simp only [bind, Except.bind]
  show (f x >>= fun _ => pure ()).run _ = _
  rw [StateT.run_bind, h]
  simp only [bind, Except.bind, uleb_one]
  show Except.ok ((), _) = _
  simp

theorem emits_u64' {n : Nat} (w : String) (h : n < 2 ^ 64) : Emits (Binary.u64 n w) (uleb n) := by
  intro s
  have h' : n < 18446744073709551616 := h
  simp only [Binary.u64, Binary.u64?, h', ↓reduceIte]
  rfl

theorem emits_limits (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) :
    Emits (Binary.limits (memLimits n mx)) (limBytes n mx) := by
  cases mx with
  | none =>
    simp only [Binary.limits, memLimits, limBytes, Option.map_none, Option.isSome_none,
      Option.getD_none]
    show Emits (do Binary.bytes [0]; Binary.u64 n.val "limit"; pure ()) ([0] ++ uleb n.val ++ [])
    have := emits_bind (emits_bytes [0])
      (emits_bind (emits_u64' (n := n.val) "limit" (by omega)) emits_pure')
    simpa using this
  | some m =>
    simp only [Binary.limits, memLimits, limBytes, Option.map_some, Option.isSome_some,
      Option.getD_some]
    show Emits (do Binary.bytes [1]; Binary.u64 n.val "limit"; Binary.u64 m.val "limit"; pure ())
      ([1] ++ uleb n.val ++ uleb m.val)
    have := emits_bind (emits_bytes [1]) (emits_bind (emits_u64' (n := n.val) "limit" (by omega))
      (emits_bind (emits_u64' (n := m.val) "limit" (by omega)) emits_pure'))
    simpa using this

theorem emits_memSec (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) :
    Emits (sect 5 (Binary.vec Binary.limits [memLimits n mx])) (memSecBytes n mx) := by
  have hv := emits_vec_single (emits_limits n mx)
  have hr : Binary.run (Binary.vec Binary.limits [memLimits n mx]) =
      .ok { bytes := ([1] ++ limBytes n mx).toArray } := by
    unfold Binary.run; rw [hv]; simp; rfl
  have hlen : ([1] ++ limBytes n mx).length < 2 ^ 32 := by
    have h1 := uleb_length_le 4 n.val (by omega)
    cases mx with
    | none => simp [limBytes]; omega
    | some m =>
      have h2 := uleb_length_le 4 m.val (by omega)
      simp [limBytes]; omega
  have := emits_sect (id := 5) hr (by simpa using hlen)
  simpa [memSecBytes] using this

theorem outputBytes_oneFuncMemOut (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32)))
    {body : List BInstr} {bb : List UInt8} (he : Emits (expr body) bb)
    (hh : hasHints body = false) (ha : attachHints [] body = .ok body)
    (hlen : (codeContent bb).length < 2 ^ 32) :
    outputBytes (oneFuncMemOut n mx body) = .ok ⟨(frameMemBytes n mx bb).toArray⟩ := by
  have e0 := emits_bytes [0, 97, 115, 109, 1, 0, 0, 0]
  have e1 := emits_typeSec
  have e3 := emits_funcSec
  have e5 := emits_memSec n mx
  have e7 := emits_exportSec
  have e10 := emits_codeSec hlen
  have en := emits_nameSec
  unfold Emits at e0 e1 e3 e5 e7 e10 en
  unfold outputBytes Binary.run output
  simp [oneFuncMemOut, oneFuncPayload, hh, ha, codeBody_eq he, codeMetadataSection, hintPayloads,
    e0, e1, e3, e5, e7, e10, en, frameMemBytes, headBytes, nameSecBytes]
  simp only [bind, Except.bind, Except.map, Except.ok.injEq, ByteArray.mk.injEq]
  apply Array.ext'
  simp

end MemWriter

section MemGrammar

open Silmaril.Wasm Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter
open Silmaril.Wasm.Wax.Full.Binary (uleb)

theorem memSec_grammar {F : Forms} (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) :
    MemSec F (memSecBytes n mx) (memMod n mx []).memories := by
  have hn := Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 n.isLt
  have hmt : MemType F (limBytes n mx)
      ⟨.i32, ⟨⟨n.val, by omega⟩, mx.map fun m => ⟨m.val, by omega⟩⟩⟩ := by
    cases mx with
    | none =>
      have := MemType.mk (F := F) (Limits.i32 (Bound.u32 (F := F) (n := ⟨n.val, by omega⟩) hn))
      simpa [limBytes] using this
    | some m =>
      have := MemType.mk (F := F)
        (Limits.i32Max (Bound.u32 (F := F) (n := ⟨n.val, by omega⟩) hn)
        (Bound.u32 (n := ⟨m.val, by omega⟩) (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 m.isLt)))
      simpa [limBytes] using this
  have hlen : ([1] ++ limBytes n mx).length < 2 ^ 32 := by
    have h1 := uleb_length_le 4 n.val (by omega)
    cases mx with
    | none => simp [limBytes]; omega
    | some m =>
      have h2 := uleb_length_le 4 m.val (by omega)
      simp [limBytes]; omega
  have hseq : Seq (Mem F) (limBytes n mx ++ [])
      [⟨.i32, ⟨⟨n.val, by omega⟩, mx.map fun m => ⟨m.val, by omega⟩⟩⟩] :=
    Seq.cons hmt Seq.nil
  rw [List.append_nil] at hseq
  exact Section.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hlen) rfl (Vec.mk u32_1 hseq)

/-- **The memory frame in the Core grammar**, custom `name` section included. -/
theorem frameMem_encodes (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32)))
    {bb : List UInt8} {code : Silmaril.Wasm.Expr} (hg : Core.Expr Forms.all bb code)
    (hd : Core.Expr.dataIdxs code = []) (hlen : (codeContent bb).length < 2 ^ 32) :
    Encodes (frameMemBytes n mx bb) (memMod n mx code) := by
  have hTy : TypeSec Forms.all [1, 7, 1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F] (treeMod .i32 code).types :=
    encSection_sound (fun _ => encVec_sound_id (fun _ _ _ hr => encRecType_sound hr) hty)
      (fun h0 => absurd h0 (by decide)) hs1
  have hFn : FuncSec [3, 2, 1, 0] ((treeMod .i32 code).funcs.map fun f => f.type) :=
    encSection_sound
      (fun _ => encVec_sound (g := fun f => f.type)
        (fun f _ b hb => by cases Except.ok.inj hb; exact encIdx_sound f.type) hfn)
      (fun h0 => absurd h0 (by decide)) hs3
  have hEx : ExportSec [7, 7, 1, 3, 114, 117, 110, 0, 0] (treeMod .i32 code).exports :=
    encSection_sound (fun _ => encVec_sound_id (fun _ _ _ he => encExport_sound he) hex)
      (fun h0 => absurd h0 (by decide)) hs7
  have hMe := memSec_grammar (F := Forms.all) n mx
  have hbl : bb.length + 1 < 2 ^ 32 := by
    simp [codeContent] at hlen; omega
  have hFunc : Func Forms.all ([0] ++ bb) (([] : List (List ValType)).flatten, code) :=
    Core.Func.mk (Vec.mk (n := [0]) (b := []) u32_0 Seq.nil) hg (by simp)
  have hCode : Code Forms.all (uleb (bb.length + 1) ++ ([0] ++ bb)) ([], code) :=
    Code.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hbl) (by simp) hFunc
  have hseq : Seq (Code Forms.all) (uleb (bb.length + 1) ++ ([0] ++ bb) ++ []) [([], code)] :=
    Seq.cons hCode Seq.nil
  rw [List.append_nil] at hseq
  have hcc : codeContent bb = [1] ++ (uleb (bb.length + 1) ++ ([0] ++ bb)) := by
    simp [codeContent]
  have hCo : CodeSec Forms.all ([10] ++ uleb (codeContent bb).length ++ codeContent bb)
      [([], code)] := by
    refine Section.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hlen) rfl ?_
    rw [hcc]
    exact Vec.mk (n := [1]) u32_1 hseq
  have hM := Core.Module.mk (F := Forms.all) Customs.nil hTy Customs.nil
    (empty_section (G := Vec (Core.Import Forms.all))) Customs.nil hFn
    Customs.nil (empty_section (G := Vec (Core.Table Forms.all))) Customs.nil
    hMe Customs.nil TagSec.absent
    Customs.nil (empty_section (G := Vec (Core.Global Forms.all))) Customs.nil hEx
    Customs.nil (startSec_sound (st := none) encSection_zero) Customs.nil
    (empty_section (G := Vec (Core.Elem Forms.all))) Customs.nil DataCntSec.absent
    Customs.nil hCo Customs.nil (empty_section (G := Vec (Core.Data Forms.all))) name_custom
    (fun n hn => by cases hn) (Or.inr (by simp [codesDataIdxs, hd])) (by simp [treeMod])
  convert hM using 1
  · simp [frameMemBytes, headBytes, magic, version]
  · simp [memMod, treeMod, zipFuncs]

/-- The certified Core decoder reads the memory frame back as exactly `memMod n mx code`. -/
theorem decode_frameMem (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) {bb : List UInt8}
    {code : Silmaril.Wasm.Expr} (hg : Core.Expr Forms.all bb code)
    (hd : Core.Expr.dataIdxs code = []) (hlen : (codeContent bb).length < 2 ^ 32) :
    Decode.decodeModule ⟨(frameMemBytes n mx bb).toArray⟩ = .ok (memMod n mx code) :=
  Decode.decodeModule_complete (frameMem_encodes n mx hg hd hlen) (by
    intro f hf; simp [memMod, treeMod] at hf; subst hf; simp)

end MemGrammar

section Compose

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

theorem withinLocalsLimit_treeMod (code : Silmaril.Wasm.Expr) :
    Binary.Core.WithinLocalsLimit (treeMod .i32 code) := by
  intro f hf; simp [treeMod] at hf; subst hf; simp

theorem toList_frame (bb : List UInt8) :
    (⟨(frameBytes bb).toArray⟩ : ByteArray).data.toList = frameBytes bb := rfl

theorem writer_core {body : List Target.BInstr} {bb : List UInt8} {code : Silmaril.Wasm.Expr}
    (he : Binary.Decode.Emits (Binary.expr body) bb) (hh : Binary.hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hlen : (codeContent bb).length < 2 ^ 32)
    (hg : Binary.Core.Expr Binary.Core.Forms.all bb code)
    (hd : Binary.Core.Expr.dataIdxs code = []) :
    Binary.outputBytes (oneFuncOut body) = .ok ⟨(frameBytes bb).toArray⟩ ∧
      Binary.Core.Encodes (frameBytes bb) (treeMod .i32 code) ∧
      Binary.Core.Decode.decodeModule ⟨(frameBytes bb).toArray⟩ = .ok (treeMod .i32 code) ∧
      Binary.Core.decode? ⟨(frameBytes bb).toArray⟩ = some (treeMod .i32 code) :=
  ⟨outputBytes_oneFuncOut he hh ha hlen, frame_encodes hg hd hlen, decode_frame hg hd hlen,
    Binary.Core.decode?_eq_some_iff'.mpr
      ⟨toList_frame bb ▸ frame_encodes hg hd hlen, withinLocalsLimit_treeMod code⟩⟩

theorem framing_oneFuncOut (body : List Target.BInstr) :
    Bridge.framing (oneFuncOut body).encoding = .core := rfl

theorem encodeChecked_oneFuncOut {body : List Target.BInstr} {bb : List UInt8}
    {code : Silmaril.Wasm.Expr} {l : Bridge.Layout}
    (he : Binary.Decode.Emits (Binary.expr body) bb) (hh : Binary.hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hlen : (codeContent bb).length < 2 ^ 32)
    (hg : Binary.Core.Expr Binary.Core.Forms.all bb code)
    (hd : Binary.Core.Expr.dataIdxs code = [])
    (hp : Bridge.toCoreModule (oneFuncPayload body) = .ok (treeMod .i32 code, l)) :
    Bridge.encodeChecked (oneFuncOut body) = .ok ⟨(frameBytes bb).toArray⟩ := by
  refine (Bridge.encodeChecked_eq_ok _ _).mpr ⟨treeMod .i32 code, l, hp,
    outputBytes_oneFuncOut he hh ha hlen, ?_⟩
  rw [framing_oneFuncOut]
  exact ⟨toList_frame bb ▸ frame_encodes hg hd hlen, withinLocalsLimit_treeMod code⟩

theorem itOutput_eq (c a b : BTree) : itOutput c a b = oneFuncOut (itBcode c a b) := rfl

theorem itOutput_writer_of {c a b : BTree}
    (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Bridge.encodeChecked (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Binary.Core.Encodes (frameBytes (itBodyBytes c a b)) (iMod c a b) ∧
      Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iMod c a b) ∧
      Binary.Core.decode? ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = some (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) := by
  have he := emits_itBcode c a b
  have hh := hasHints_itBcode c a b
  have ha := attachHints_itBcode c a b
  obtain ⟨hw, hE, hD, hd⟩ := writer_core he hh ha hsz (itBodyBytes_grammar c a b) (dataIdxs_ite c a b)
  exact ⟨hw, encodeChecked_oneFuncOut he hh ha hsz (itBodyBytes_grammar c a b) (dataIdxs_ite c a b)
    (toCoreModule_itPayload c a b), hE, hD, hd,
    decompileBytes_iMod_of_encodes (toList_frame _ ▸ hE)⟩

theorem toOutput_writer_of (po : Options) {m : Module Loc} {c a b : BTree}
    (hL : Lower.lowerModule m (Pipeline.moduleOptions po) = .ok (itLowered c a b))
    (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Pipeline.toOutput po m = .ok (itOutput c a b) ∧
      Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) := by
  obtain ⟨hw, -, -, hD, -, hdc⟩ := itOutput_writer_of hsz
  exact ⟨toOutput_of_lower po hL, hw, hD, hdc⟩

theorem toOutput_writer_ite {c a b : BTree} (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) {p : Module Loc} (hp : SameUpToLoc p (iAst c a b))
    (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Pipeline.toOutput {} p = .ok (itOutput c a b) ∧
      Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  toOutput_writer_of {} (lowerIT_of c a b hr hd p hp) hsz

theorem compile_of_parse {src : ByteArray} {p : Module Loc} (hp : parseBytes src = .ok p)
    (hc : Pipeline.openConds p = []) :
    Pipeline.compile {} src =
      (Pipeline.toOutput {} p >>= fun out => (Binary.outputBytes out).mapError .encode) := by
  unfold Pipeline.compile
  simp only [frontEnd, hp, specialize, Except.mapError, bind, Except.bind, hc,
    List.isEmpty_nil, ↓reduceIte]

theorem compile_ite_of_parse {c a b : BTree} (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) {src : ByteArray} {p : Module Loc}
    (hp : parseBytes src = .ok p) (hs : SameUpToLoc p (iAst c a b))
    (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32) :
    Pipeline.compile {} src = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) := by
  obtain ⟨ht, hw, hD, hdc⟩ := toOutput_writer_ite hr hd hs (codeContent_length_lt hsz)
  refine ⟨?_, hD, hdc⟩
  rw [compile_of_parse hp (openConds_ite hs), ht]
  simp [bind, Except.bind, hw, Except.mapError]

theorem compile_iModText {c a b : BTree} (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32) :
    Pipeline.compile {} (iModText c a b).toUTF8 = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) := by
  obtain ⟨p, hp, -, hs⟩ := parse_iModText c a b
  exact compile_ite_of_parse hr hd hp hs hsz

theorem compile_roundTrip_ite {c a b : BTree} (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32)
    {bytes₀ : ByteArray} (he : Binary.Core.Encodes bytes₀.data.toList (iMod c a b)) :
    ∃ str, Convert.decompileBytes bytes₀ = .ok (iAst c a b) ∧ Render.render (iAst c a b) = .ok str ∧
      Pipeline.compile {} str.toUTF8 = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        Binary.Core.Decode.decodeModule bytes₀ := by
  obtain ⟨str, p, -, hR, hp, -, hs⟩ := sourcePrefix_ite c a b
  obtain ⟨hC, hD, -⟩ := compile_ite_of_parse hr hd hp hs hsz
  refine ⟨str, decompileBytes_iMod_of_encodes he, hR, hC, ?_⟩
  rw [hD, Binary.Core.Decode.decodeModule_complete he (iMod_withinLocalsLimit c a b)]

end Compose

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter
