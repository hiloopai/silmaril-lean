module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.TextSeq.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.StringLit.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Thms

@[expose] public section

/-! # Proofs: field round trips -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

theorem identOk_head {w : String} {c : Char} (hw : IdentOk w c = true) :
    ∃ c0 rest, w.toList = c0 :: rest ∧ c0 ≠ ' ' ∧ c0 ≠ '\t' := by
  unfold IdentOk at hw
  cases hwl : w.toList with
  | nil => rw [hwl] at hw; cases hw
  | cons c0 rest =>
    rw [hwl] at hw
    simp only [PlainStart, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
    exact ⟨c0, rest, rfl, hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

theorem seg_ident {src : LexSource} {pre post : List Char} {w : String} {c : Char}
    (hw : IdentOk w c = true) (h : src.chars.toList = pre ++ w.toList ++ c :: post) :
    RunSeg src pre.length (pre.length + w.length) 1 [.ident w] := by
  unfold IdentOk at hw
  cases hwl : w.toList with
  | nil => rw [hwl] at hw; cases hw
  | cons c0 rest =>
    rw [hwl] at hw h
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨hp, hs⟩, hr⟩, ha⟩, hns⟩, hl⟩, hb⟩, hc⟩ := hw
    have hws : String.ofList (c0 :: rest) = w := by rw [← hwl, String.ofList_toList]
    have hns' : String.ofList (c0 :: rest) ∉ fixedTokens.map (·.1) := by
      rw [hws]; intro hm; rw [List.contains_eq_any_beq] at hns
      simp only [List.any_eq_false, beq_iff_eq] at hns
      exact hns _ hm rfl
    have hlen : (c0 :: rest).length = w.length := by rw [← hwl, String.length_toList]
    have := step_ident' (src := src) h hp hb hs hr hc ha hns' hl
    rw [hws, hlen] at this
    exact RunSeg.tok this (by rw [← hlen]; simp) (by simp)

/-- The import keywords `fn`, `let` and `const`, each followed by a space. -/
def ImportKw (kw : String) (k : Token) : Prop :=
  (kw = "fn" ∧ k = .fn) ∨ (kw = "let" ∧ k = .let_) ∨ (kw = "const" ∧ k = .const)

theorem seg_kw {src : LexSource} {pre post : List Char} {kw : String} {k : Token}
    (hk : ImportKw kw k) (h : src.chars.toList = pre ++ kw.toList ++ ' ' :: post) :
    RunSeg src pre.length (pre.length + kw.length) 1 [k] := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact seg_fixed (s := "fn") (c0 := 'f') (rest := ['n']) rfl (by decide) h (by decide)
      (by decide) (by decide) (by decide) (by simp)
  · exact seg_fixed (s := "let") (c0 := 'l') (rest := ['e', 't']) rfl (by decide) h (by decide)
      (by decide) (by decide) (by decide) (by simp)
  · exact seg_fixed (s := "const") (c0 := 'c') (rest := ['o', 'n', 's', 't']) rfl (by decide) h
      (by decide) (by decide) (by decide) (by decide) (by simp)

theorem importKw_head {kw : String} {k : Token} (hk : ImportKw kw k) :
    ∃ c0 rest, kw.toList = c0 :: rest := by
  rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨_, _, rfl⟩

/-- **The import line** `import "m" kw x: y;` and its newline. -/
theorem textSeg_importLine (m : List UInt8) {kw : String} {k : Token} (hk : ImportKw kw k)
    (x y : String) (hx : IdentOk x ':' = true) (hy : IdentOk y ';' = true) :
    TextSeg ("import " ++ Render.stringLit m ++ " " ++ kw ++ " " ++ x ++ ": " ++ y ++ ";\n")
      [.import_, .string m, k, .ident x, .colon, .ident y, .semi] := by
  intro src pre R hX
  obtain ⟨f0, fr, hfl, hf1, hf2⟩ := identOk_head hx
  obtain ⟨t0, tr, htl, ht1, ht2⟩ := identOk_head hy
  obtain ⟨k0, kr, hkl⟩ := importKw_head hk
  have hS := StringLit.stringLit_toList m
  generalize hSdef : Render.stringLit m = S at hS hX ⊢
  generalize hB : StringLit.body m = B at hS
  have hT : ("import " ++ S ++ " " ++ kw ++ " " ++ x ++ ": " ++ y ++ ";\n").toList =
      ['i','m','p','o','r','t'] ++ ' ' :: S.toList ++ ' ' :: kw.toList ++ ' ' :: x.toList ++
        ':' :: ' ' :: y.toList ++ [';', '\n'] := by
    simp [String.toList_append]
  rw [hT] at hX
  let R5 : List Char := y.toList ++ ';' :: '\n' :: R
  let R4 : List Char := x.toList ++ ':' :: ' ' :: R5
  let R3 : List Char := kw.toList ++ ' ' :: R4
  let R2 : List Char := S.toList ++ ' ' :: R3
  let P1 : List Char := pre ++ ['i','m','p','o','r','t']
  let P2 : List Char := P1 ++ [' '] ++ S.toList
  let P3 : List Char := P2 ++ [' '] ++ kw.toList
  let P4 : List Char := P3 ++ [' '] ++ x.toList
  let P5 : List Char := P4 ++ [':', ' ']
  let P6 : List Char := P5 ++ y.toList
  have e : src.chars.toList = pre ++ ['i','m','p','o','r','t'] ++ ' ' :: R2 := by
    rw [hX]; simp [R2, R3, R4, R5]
  have s1 := seg_fixed (src := src) (s := "import") (t := .import_) (c0 := 'i')
    (rest := ['m','p','o','r','t']) (c := ' ') rfl (by decide) e (by decide) (by decide)
    (by decide) (by decide) (by simp)
  have s2 := seg_space (src := src) (pre := P1) (d := '"') (post := B ++ '"' :: ' ' :: R3)
    (by rw [e]; simp only [R2]; rw [hS]; simp [P1]) (by decide) (by decide)
  have s3 := RunSeg.tok (StringLit.step_stringLit (src := src) (pre := P1 ++ [' '])
    (post := ' ' :: R3) m (by rw [e, hSdef]; simp [P1, R2]))
    (by
      have h1 : S.toList.length = S.length := String.length_toList
      have h2 := congrArg List.length hS
      simp at h2
      simp only [hSdef, ← String.length_toList] at *
      omega) (by simp)
  rw [hSdef] at s3
  have s4 := seg_space (src := src) (pre := P2) (d := k0) (post := kr ++ ' ' :: R4)
    (by rw [e]; simp [P2, P1, R2, R3, hkl]) (by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp at hkl <;> rw [← hkl.1] <;> decide)
    (by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hkl <;> rw [← hkl.1] <;> decide)
  have s5 := seg_kw (src := src) (pre := P2 ++ [' ']) (post := R4) hk
    (by rw [e]; simp [P2, P1, R2, R3])
  have s6 := seg_space (src := src) (pre := P3) (d := f0) (post := fr ++ ':' :: ' ' :: R5)
    (by rw [e]; simp [P3, P2, P1, R2, R3, R4, hfl]) hf1 hf2
  have s7 := seg_ident (src := src) (w := x) (c := ':') (pre := P3 ++ [' '])
    (post := ' ' :: R5) hx (by rw [e]; simp [P3, P2, P1, R2, R3, R4])
  have s8 := seg_fixed (src := src) (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
    (pre := P4) (post := R5) rfl (by decide) (by rw [e]; simp [P4, P3, P2, P1, R2, R3, R4])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s9 := seg_space (src := src) (pre := P4 ++ [':']) (d := t0)
    (post := tr ++ ';' :: '\n' :: R) (by rw [e]; simp [P4, P3, P2, P1, R2, R3, R4, R5, htl])
    ht1 ht2
  have s10 := seg_ident (src := src) (w := y) (c := ';') (pre := P5) (post := '\n' :: R) hy
    (by rw [e]; simp [P5, P4, P3, P2, P1, R2, R3, R4, R5])
  have s11 := seg_fixed (src := src) (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (pre := P6) (post := R) rfl (by decide)
    (by rw [e]; simp [P6, P5, P4, P3, P2, P1, R2, R3, R4, R5])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s12 := RunSeg.skip (step_newline (src := src) (pre := P6 ++ [';']) (post := R)
    (by rw [e]; simp [P6, P5, P4, P3, P2, P1, R2, R3, R4, R5])) (by omega)
  have hfL : x.toList.length = x.length := String.length_toList
  have htL : y.toList.length = y.length := String.length_toList
  have hSL : S.toList.length = S.length := String.length_toList
  have hkL : kw.toList.length = kw.length := String.length_toList
  simp only [P1, P2, P3, P4, P5, P6, List.length_append, List.length_cons, List.length_nil,
    hfL, htL, hSL, hkL] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  have hS2 : S.length = B.length + 2 := by rw [← hSL, hS]; simp
  have hf0 : x.length = fr.length + 1 := by rw [← hfL, hfl]; simp
  have ht0 : y.length = tr.length + 1 := by rw [← htL, htl]; simp
  have hk0 : kw.length = kr.length + 1 := by rw [← hkL, hkl]; simp
  have := RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s4
    (by omega)) s5 (by omega)) s6 (by omega)) s7 (by omega)) s8 (by omega)) s9 (by omega))
    s10 (by omega)) s11 (by omega)) s12 (by omega)
  refine ⟨_, this.congr rfl ?_ rfl rfl⟩
  have hl : ("import " ++ S ++ " " ++ kw ++ " " ++ x ++ ": " ++ y ++ ";\n").length =
      S.length + kw.length + x.length + y.length + 13 := by
    have e1 : ("import " ++ S ++ " " ++ kw ++ " " ++ x ++ ": " ++ y ++ ";\n").length =
        ("import " ++ S ++ " " ++ kw ++ " " ++ x ++ ": " ++ y ++ ";\n").toList.length :=
      String.length_toList.symm
    rw [e1, hT]
    simp only [List.length_append, List.length_cons, List.length_nil, hfL, htL, hSL, hkL]
    omega
  rw [hl]
  omega

theorem textSeg_fnImport (m : List UInt8) (f t : String) (hf : IdentOk f ':' = true)
    (ht : IdentOk t ';' = true) : TextSeg (fnImportText m f t) (fnImportToks m f t) :=
  textSeg_importLine m (Or.inl ⟨rfl, rfl⟩) f t hf ht

theorem identOk_sType (T : SType) : IdentOk T.name ';' = true := by
  cases T <;> decide

theorem textSeg_globalImport (m : List UInt8) (isMut : Bool) (g : String) (T : SType)
    (hg : IdentOk g ':' = true) :
    TextSeg (globalImportText m isMut g T) (globalImportToks m isMut g T) := by
  cases isMut
  · exact textSeg_importLine m (Or.inr (Or.inr ⟨rfl, rfl⟩)) g T.name hg (identOk_sType T)
  · exact textSeg_importLine m (Or.inr (Or.inl ⟨rfl, rfl⟩)) g T.name hg (identOk_sType T)

theorem render_fnImport (m : List UInt8) (f t : String) :
    Render.field (fnImportTarget m f t).desc = .ok (fnImportText m f t) := by
  simp only [fnImportTarget, Render.field, Render.importDecl, Render.attributes, fnImportText]
  apply congrArg Except.ok
  apply String.ext
  simp [String.toList_append, toString]

theorem identOk_ascii {w : String} {c : Char} (hw : IdentOk w c = true) :
    ∀ d ∈ w.toList, d.toNat < 128 := by
  unfold IdentOk at hw
  cases hwl : w.toList with
  | nil => simp
  | cons c0 rest =>
    rw [hwl] at hw
    simp only [Bool.and_eq_true] at hw
    intro d hd
    simpa using List.all_eq_true.mp hw.1.1.1.1.2 d hd

theorem asc_append {a b : String} (ha : ∀ c ∈ a.toList, c.toNat < 128)
    (hb : ∀ c ∈ b.toList, c.toNat < 128) : ∀ c ∈ (a ++ b).toList, c.toNat < 128 := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem asc_importLine (m : List UInt8) {kw : String} {k : Token} (hk : ImportKw kw k)
    {x y : String} (hx : ∀ c ∈ x.toList, c.toNat < 128) (hy : ∀ c ∈ y.toList, c.toNat < 128) :
    ∀ c ∈ ("import " ++ Render.stringLit m ++ " " ++ kw ++ " " ++ x ++ ": " ++ y ++ ";\n").toList,
      c.toNat < 128 := by
  have hkw : ∀ c ∈ kw.toList, c.toNat < 128 := by
    rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  refine asc_append (asc_append (asc_append (asc_append (asc_append (asc_append (asc_append
    (asc_append ?_ (StringLit.stringLit_ascii m)) ?_) hkw) ?_) hx) ?_) hy) ?_ <;> decide

theorem ascii_fnImport (m : List UInt8) (f t : String) (hf : IdentOk f ':' = true)
    (ht : IdentOk t ';' = true) : ∀ c ∈ (fnImportText m f t).toList, c.toNat < 128 :=
  asc_importLine m (Or.inl ⟨rfl, rfl⟩) (identOk_ascii hf) (identOk_ascii ht)

theorem fieldRT_fnImport (m : List UInt8) (f t : String) (hf : IdentOk f ':' = true)
    (ht : IdentOk t ';' = true) : FieldRT (fnImportSeg m f t) (fnImportText m f t) :=
  ⟨render_fnImport m f t, ascii_fnImport m f t hf ht, textSeg_fnImport m f t hf ht,
    fnImportSeg_ok m f t⟩

theorem render_globalImport (m : List UInt8) (isMut : Bool) (g : String) (T : SType) :
    Render.field (globalImportTarget m isMut g T).desc = .ok (globalImportText m isMut g T) := by
  cases T <;> cases isMut <;>
  · simp only [globalImportTarget, Render.field, Render.importDecl, Render.attributes,
      globalImportText, mutText, SType.full, SType.name, Render.valType]
    apply congrArg Except.ok
    apply String.ext
    simp [String.toList_append, toString]

theorem ascii_globalImport (m : List UInt8) (isMut : Bool) (g : String) (T : SType)
    (hg : IdentOk g ':' = true) : ∀ c ∈ (globalImportText m isMut g T).toList, c.toNat < 128 := by
  have hT : ∀ c ∈ T.name.toList, c.toNat < 128 := by cases T <;> decide
  cases isMut
  · exact asc_importLine m (Or.inr (Or.inr ⟨rfl, rfl⟩)) (identOk_ascii hg) hT
  · exact asc_importLine m (Or.inr (Or.inl ⟨rfl, rfl⟩)) (identOk_ascii hg) hT

theorem fieldRT_globalImport (m : List UInt8) (isMut : Bool) (g : String) (T : SType)
    (hg : IdentOk g ':' = true) :
    FieldRT (globalImportSeg m isMut g T) (globalImportText m isMut g T) :=
  ⟨render_globalImport m isMut g T, ascii_globalImport m isMut g T hg,
    textSeg_globalImport m isMut g T hg, globalImportSeg_ok m isMut g T⟩

/-! ## The module round trip -/

theorem mapM_field : ∀ (rts : List (FieldSeg × String)), (∀ p ∈ rts, FieldRT p.1 p.2) →
    (rts.map (fun p => p.1.target)).mapM (fun f => Render.field f.desc) = .ok (rts.map (·.2))
  | [], _ => rfl
  | p :: rts, h => by
    have h1 := (h p (List.mem_cons_self ..)).1
    have h2 := mapM_field rts (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.mapM_cons, h1, h2]
    rfl

theorem render_fields (rts : List (FieldSeg × String)) (h : ∀ p ∈ rts, FieldRT p.1 p.2) :
    Render.render (rts.map (fun p => p.1.target)) = .ok (String.join (rts.map (·.2))) := by
  simp only [Render.render, mapM_field rts h]
  rfl

theorem parseString_render_fields (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  let ps : List TextPiece := rts.map fun p => ⟨p.2, p.1.toks⟩
  have hjt : TextPiece.joinText ps = String.join (rts.map (·.2)) := by
    simp [ps, TextPiece.joinText, Function.comp_def]
  have hjk : TextPiece.joinKinds ps = segsToks (rts.map (·.1)) := by
    simp [ps, TextPiece.joinKinds, segsToks, List.flatMap_map]
  have hseg : ∀ q ∈ ps, TextSeg q.text q.kinds := by
    intro q hq
    simp only [ps, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (h p hp).2.2.1
  have hasc : ∀ c ∈ (TextPiece.joinText ps).toList, c.toNat < 128 := by
    rw [hjt]
    intro c hc
    simp only [String.toList_join, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨_, ⟨p, hp, rfl⟩, hc⟩ := hc
    exact (h p hp).2.1 c hc
  obtain ⟨ts, hlex, hk⟩ := LexInt.lex_join hseg hasc
  rw [hjt] at hlex
  rw [hjk] at hk
  have hok : ∀ sg ∈ rts.map (·.1), sg.Ok := by
    intro sg hsg
    simp only [List.mem_map] at hsg
    obtain ⟨p, hp, rfl⟩ := hsg
    exact (h p hp).2.2.2
  obtain ⟨p, hp, hrel⟩ := parseTokens_fieldSeq (ts := ts) (segs := rts.map (fun p : FieldSeg × String => p.1)) hk hok
  refine ⟨_, p, render_fields rts h, ?_, by rw [hrel]; simp⟩
  simp only [parseString, parseBytes, hlex, hp]

/-- One import of the mixed import family, with its round-trip contract. -/
def ImportRT (p : FieldSeg × String) : Prop :=
  (∃ m f t, IdentOk f ':' = true ∧ IdentOk t ';' = true ∧
    p = (fnImportSeg m f t, fnImportText m f t)) ∨
  (∃ m isMut g T, IdentOk g ':' = true ∧
    p = (globalImportSeg m isMut g T, globalImportText m isMut g T))

theorem parseString_render_imports (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, ImportRT p) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with ⟨m, f, t, hf, ht, rfl⟩ | ⟨m, isMut, g, T, hg, rfl⟩
  · exact fieldRT_fnImport m f t hf ht
  · exact fieldRT_globalImport m isMut g T hg

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
