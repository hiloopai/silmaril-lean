module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs

@[expose] public section

/-! # Proofs: the production writer on the resolver's multi-function output -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)

/-! ## The payload is a shell -/

theorem bval_num (t : Silmaril.Wasm.IntType) : numVal (bval t) = true := by cases t <;> rfl

theorem mgroup_shell (t : Silmaril.Wasm.IntType) : mgroup t = shellRec [bval t, bval t] [bval t] := rfl

theorem shell_multi (fs : List (String × MFn)) (R : MFn → List BInstr) : Shell (multiPayload fs R) where
  imports := rfl
  tables := rfl
  memories := rfl
  tags := rfl
  globals := rfl
  start := rfl
  elem := rfl
  data := rfl
  types := by
    intro r hr
    simp only [multiPayload_types, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
    · refine ⟨_, _, mgroup_shell _, ?_, ?_⟩ <;> simp [bval_num]
  exports := by
    intro e he
    simp only [multiPayload, List.mem_map] at he
    obtain ⟨⟨p, i⟩, _, rfl⟩ := he
    rfl
  locals := by
    intro c hc v hv
    simp only [multiPayload, List.mem_map] at hc
    obtain ⟨p, _, rfl⟩ := hc
    rw [List.eq_of_mem_replicate hv]
    exact bval_num _

/-! ## Body bytes -/

theorem forall₂_of_exists {α β : Type} {P : α → β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, P a b) → ∃ bs, List.Forall₂ P l bs
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := forall₂_of_exists (l := l) fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: bs, .cons hb hbs⟩

theorem emits_det {e : Binary.Enc Unit} {b₁ b₂ : List UInt8} (h₁ : Emits e b₁) (h₂ : Emits e b₂) :
    b₁ = b₂ := by
  have h := (h₁ {}).symm.trans (h₂ {})
  simpa using h

/-! ## Sizes -/

theorem le_flatMap {α : Type} {g : α → List UInt8} :
    ∀ {l : List α} {x : α}, x ∈ l → (g x).length ≤ (l.flatMap g).length
  | a :: l, x, h => by
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_flatMap (g := g) h; omega

theorem le_vecBytes {α : Type} {g : α → List UInt8} {l : List α} {x : α} (h : x ∈ l) :
    (g x).length ≤ (vecBytes g l).length := by
  have := le_flatMap (g := g) h
  simp only [vecBytes, List.length_append]; omega

theorem byteArray_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r hlt ih =>
    have hi : i < b.data.toList.length := by simpa using hlt
    rw [ih, List.drop_eq_getElem_cons hi]
    simp [ByteArray.get!, getElem!_pos, hlt]
  | case2 i r hlt =>
    have hle : b.data.toList.length ≤ i := by simpa using Nat.le_of_not_lt hlt
    simp [List.drop_eq_nil_of_le hle]

theorem toList_length (b : ByteArray) : b.toList.length = b.size := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop]
  simp only [List.reverse_nil, List.nil_append, List.drop_zero, Array.length_toList, ByteArray.size]

theorem le_codeContent {P : Target.Module} {bbs : List (List UInt8)} :
    ∀ p ∈ P.code.zip bbs, (funcBytes p.1.locals p.2).length ≤ (codeContent P bbs).length := by
  intro p hp
  simp only [codeContent, List.length_append]
  suffices ∀ (cs : List Code) (bs : List (List UInt8)), p ∈ cs.zip bs →
      (funcBytes p.1.locals p.2).length ≤
        (List.zipWith (fun c bb => entryBytes c.locals bb) cs bs).flatten.length by
    have := this _ _ hp; omega
  intro cs bs h
  induction cs generalizing bs with
  | nil => simp at h
  | cons c cs ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.zip_cons_cons, List.mem_cons] at h
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append]
      rcases h with rfl | h
      · simp [entryBytes]; omega
      · have := ih bs h; omega

/-- `Fits` for the resolver's payload, from the section sizes and the decoder's local limit. -/
theorem fits_multi {fs : List (String × MFn)} {R : MFn → List BInstr} {bbs : List (List UInt8)}
    (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hfun : (funcContent (multiPayload fs R)).length < 2 ^ 32)
    (hexp : (exportContent (multiPayload fs R)).length < 2 ^ 32)
    (hcode : (codeContent (multiPayload fs R) bbs).length < 2 ^ 32) :
    Fits (multiPayload fs R) bbs where
  types_len := by simp
  arity := by
    intro r hr s hs ft hft
    simp only [multiPayload_types, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
    · simp only [mgroup, List.mem_singleton] at hs
      subst hs
      cases hft
      decide
  functions_len := by simpa [multiPayload] using hlen
  fun_idx := by
    intro n hn
    simp only [multiPayload, List.mem_map] at hn
    obtain ⟨p, _, rfl⟩ := hn
    cases p.2.t <;> decide
  exports_len := by simpa [multiPayload] using hlen
  names := by
    intro e he
    have h1 := le_vecBytes (g := exportBytes) he
    have h2 : e.name.toUTF8.size ≤ (exportBytes e).length := by
      simp [exportBytes, toList_length]; omega
    simp only [exportContent] at hexp
    omega
  export_idx := by
    intro e he
    simp only [multiPayload, List.mem_map] at he
    obtain ⟨⟨p, i⟩, hm, rfl⟩ := he
    have := List.mem_zipIdx hm
    simp at this ⊢
    omega
  code_len := by simpa [multiPayload] using hlen
  locals := by
    intro c hc
    simp only [multiPayload, List.mem_map] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    have := hnl p hp
    simp [Silmaril.Wasm.Binary.Core.Decode.maxLocals] at this ⊢
    omega
  bodies := fun p hp => Nat.lt_of_le_of_lt (le_codeContent p hp) hcode
  type_sec := by
    rw [show (typeContent (multiPayload fs R)).length = 13 by kernel_rfl]; decide
  func_sec := hfun
  export_sec := hexp
  code_sec := hcode

/-! ## The resolver's names are accepted by the writer -/

theorem nameMapBytes_nil : (nameMapBytes []).length = 1 := by kernel_rfl

theorem indirectMapBytes_nil : (indirectMapBytes []).length = 1 := by kernel_rfl

theorem nameMap_le_sub {id : UInt8} {l : List (Nat × String)} (h : l ≠ []) :
    (nameMapBytes l).length ≤ (nameSubBytes id l).length := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp [nameSubBytes]; omega

theorem indirectMap_le_sub {id : UInt8} {l : List (Nat × List (Nat × String))} (h : l ≠ []) :
    (indirectMapBytes l).length ≤ (indirectSubBytes id l).length := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp [indirectSubBytes]; omega

theorem name_le_map {l : List (Nat × String)} {p : Nat × String} (hp : p ∈ l) :
    p.2.toUTF8.size ≤ (nameMapBytes l).length := by
  have := le_vecBytes (g := fun p : Nat × String => Binary.uleb p.1 ++ Binary.uleb p.2.toUTF8.size ++ p.2.toUTF8.toList) hp
  simp only [List.length_append, toList_length] at this
  simp only [nameMapBytes]; omega

theorem inner_le_map {l : List (Nat × List (Nat × String))} {p : Nat × List (Nat × String)}
    (hp : p ∈ l) : (nameMapBytes p.2).length ≤ (indirectMapBytes l).length := by
  have := le_vecBytes (g := fun p : Nat × List (Nat × String) => Binary.uleb p.1 ++ nameMapBytes p.2) hp
  simp only [List.length_append] at this
  simp only [indirectMapBytes]; omega

theorem nameMapOk_nil : NameMapOk [] := ⟨.nil, by decide, by simp, by rw [nameMapBytes_nil]; decide⟩

theorem indirectOk_nil : IndirectMapOk [] :=
  ⟨.nil, by decide, by simp, by rw [indirectMapBytes_nil]; decide⟩

/-- A map of consecutive indices `0, …, n - 1`, with its bytes bounded. -/
theorem nameMapOk_range {n : Nat} {f : Nat → String} (hn : n < 2 ^ 32)
    (hs : (nameMapBytes ((List.range n).map fun i => (i, f i))).length < 2 ^ 32) :
    NameMapOk ((List.range n).map fun i => (i, f i)) where
  sorted := List.pairwise_map.mpr (List.pairwise_lt_range.imp id)
  len := by simpa using hn
  entries := by
    intro p hp
    refine ⟨?_, Nat.lt_of_le_of_lt (name_le_map hp) hs⟩
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    omega
  size := hs

theorem mem_of_mem_zipIdx {α : Type} {l : List α} {x : α} {k n : Nat} (h : (x, k) ∈ l.zipIdx n) :
    x ∈ l := by
  obtain ⟨h1, h2, e⟩ := List.mem_zipIdx h
  rw [e]; exact List.getElem_mem _

theorem zipIdx_pairwise {α : Type} :
    ∀ (l : List α) (k : Nat), (l.zipIdx k).Pairwise fun a b => a.2 < b.2
  | [], _ => .nil
  | a :: l, k => by
    rw [List.zipIdx_cons]
    refine List.Pairwise.cons (fun b hb => ?_) (zipIdx_pairwise l (k + 1))
    obtain ⟨x, i⟩ := b
    have := List.mem_zipIdx hb
    simp at this ⊢
    omega

theorem names_le {fs : List (String × MFn)} :
    (nameSubBytes 1 (multiNames fs).functions).length + (indirectSubBytes 2 (multiNames fs).locals).length +
      (nameSubBytes 4 (multiNames fs).types).length ≤ (nameContentBytes (multiNames fs) true).length := by
  simp only [nameContentBytes, List.length_append]; omega

/-- The resolver's names are accepted by the writer, given the `name` content's size. -/
theorem namesOk_multi {fs : List (String × MFn)} (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hname : (nameContentBytes (multiNames fs) true).length < 2 ^ 32) :
    NamesOk (multiNames fs) where
  direct := by
    have hle := @names_le fs
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h | h | h | h | h | h <;> subst h
    · -- functions
      by_cases he : (multiNames fs).functions = []
      · rw [he]; exact nameMapOk_nil
      · have h1 := nameMap_le_sub (id := 1) he
        exact nameMapOk_range (n := fs.length) (f := Decompile.Convert.funcName) hlen
          (show (nameMapBytes (multiNames fs).functions).length < 2 ^ 32 by omega)
    · -- types
      have h4 := nameMap_le_sub (id := 4) (l := (multiNames fs).types) (by simp [multiNames])
      exact nameMapOk_range (n := 2) (f := Decompile.Convert.typeName) (by decide) (by
        have : (multiNames fs).types = (List.range 2).map fun i => (i, Decompile.Convert.typeName i) := rfl
        rw [← this]; omega)
    all_goals exact nameMapOk_nil
  indirect := by
    have hle := @names_le fs
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h <;> subst h
    · by_cases he : (multiNames fs).locals = []
      · rw [he]; exact indirectOk_nil
      have hs : (indirectMapBytes (multiNames fs).locals).length < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (indirectMap_le_sub (id := 2) he) (by omega)
      refine ⟨?_, by simpa [multiNames] using hlen, ?_, hs⟩
      · simp only [multiNames]
        exact List.pairwise_map.mpr (zipIdx_pairwise fs 0)
      · intro p hp
        have hin := Nat.lt_of_le_of_lt (inner_le_map hp) hs
        simp only [multiNames, List.mem_map] at hp
        obtain ⟨⟨q, i⟩, hm, rfl⟩ := hp
        have hi := List.mem_zipIdx hm
        have hq : q ∈ fs := mem_of_mem_zipIdx hm
        refine ⟨by simp at hi ⊢; omega, ?_⟩
        refine nameMapOk_range (f := Decompile.Convert.localName) ?_ hin
        show 2 + q.2.nl < 2 ^ 32
        have := hnl q hq
        simp [Silmaril.Wasm.Binary.Core.Decode.maxLocals] at this
        omega
    all_goals exact indirectOk_nil

/-! ## The composition -/

theorem bodies_multi {fs : List (String × MFn)} {R : MFn → List BInstr}
    {C : MFn → List Silmaril.Wasm.Instr}
    (hfrag : ∀ p ∈ fs, Binary.CoreGrammar.Frag.list (R p.2) = true)
    (hc : ∀ p ∈ fs, Bridge.toCoreInstrs (R p.2) = .ok (C p.2)) :
    ∃ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb ∧
      ∀ e, Bridge.toCoreInstrs c.body = .ok e →
        Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb e)
      (multiPayload fs R).code bbs := by
  refine forall₂_of_exists fun c hc' => ?_
  simp only [multiPayload, List.mem_map] at hc'
  obtain ⟨p, hp, rfl⟩ := hc'
  obtain ⟨bb, he, hg⟩ := Binary.CoreGrammar.expr_core (F := Silmaril.Wasm.Binary.Core.Forms.all)
    (hfrag p hp) (hc p hp)
  refine ⟨bb, he, fun e he' => ?_⟩
  rw [hc p hp] at he'
  cases he'
  exact hg

/-- **The resolver's multi-function output through the production writer and the certified
decoder.** -/
theorem multiOutput_decode (fs : List (String × MFn)) (R : MFn → List BInstr)
    (C : MFn → List Silmaril.Wasm.Instr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2))
    (hfrag : ∀ p ∈ fs, Binary.CoreGrammar.Frag.list (R p.2) = true)
    (hc : ∀ p ∈ fs, Bridge.toCoreInstrs (R p.2) = .ok (C p.2))
    (hhint : ∀ p ∈ fs, Binary.hasHints (R p.2) = false ∧ attachHints [] (R p.2) = .ok (R p.2))
    (hd : ∀ p ∈ fs, Silmaril.Wasm.Binary.Core.Expr.dataIdxs (C p.2) = [])
    (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hfun : (funcContent (multiPayload fs R)).length < 2 ^ 32)
    (hexp : (exportContent (multiPayload fs R)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) (multiPayload fs R).code bbs →
      (codeContent (multiPayload fs R) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames fs) true).length + 5 < 2 ^ 32) :
    ∃ b, Resolve.module_ {} (multiLowered fs) = .ok (multiOutput fs R) ∧
      Binary.outputBytes (multiOutput fs R) = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (multiMod fs C) := by
  obtain ⟨bbs, hbb⟩ := bodies_multi hfrag hc
  have he := hbb.imp fun _ _ h => h.1
  have hb := hbb.imp fun _ _ h => h.2
  have hs := shell_multi fs R
  have hf := fits_multi hlen hnl hfun hexp (hcode bbs he)
  have hm := toCoreModule_multiPayload fs R C hlen.le hc
  have hh : ∀ c ∈ (multiPayload fs R).code,
      Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body := by
    intro c hc'
    simp only [multiPayload, List.mem_map] at hc'
    obtain ⟨p, hp, rfl⟩ := hc'
    exact hhint p hp
  have hd' : ∀ f ∈ (multiMod fs C).funcs, Silmaril.Wasm.Binary.Core.Expr.dataIdxs f.body = [] := by
    intro f hf'
    simp only [multiMod, List.mem_map] at hf'
    obtain ⟨p, hp, rfl⟩ := hf'
    exact hd p hp
  have hmax : ∀ c ∈ (multiPayload fs R).code, c.locals.length ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals := by
    intro c hc'
    simp only [multiPayload, List.mem_map] at hc'
    obtain ⟨p, hp, rfl⟩ := hc'
    simpa using hnl p hp
  have hn := emits_nameBody (labels := true) rfl (namesOk_multi hlen hnl (by omega))
  have hw := outputBytes_named_shell hs he hh hf (emits_nameSection hn hname)
  refine ⟨_, resolve_multiLowered_output fs R h, hw, ?_⟩
  exact decode_outputBytes_named_shell hs he hh hf hm hb hd' hmax hn hname hw

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter
