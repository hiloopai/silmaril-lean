module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Thms

@[expose] public section

/-! # Proofs: production `parseTokens` over a sequence of field cursors -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

theorem segsToks_cons (s : FieldSeg) (segs : List FieldSeg) :
    segsToks (s :: segs) = s.toks ++ segsToks segs := by simp [segsToks]

theorem length_le_segsToks : ∀ (segs : List FieldSeg), (∀ s ∈ segs, s.Ok) →
    segs.length ≤ (segsToks segs).length
  | [], _ => by simp [segsToks]
  | s :: segs, h => by
    obtain ⟨⟨t, rest, ht, -⟩, -⟩ := h s (List.mem_cons_self ..)
    have := length_le_segsToks segs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [segsToks_cons, List.length_append, ht]; simp; omega

theorem toks_le_segsToks : ∀ (segs : List FieldSeg), ∀ s ∈ segs,
    s.toks.length ≤ (segsToks segs).length
  | [], _, h => by simp at h
  | x :: segs, s, h => by
    rw [segsToks_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := toks_le_segsToks segs s h; omega

/-- **The `fieldList` loop** over any segment list whose segments are `Ok`, at a fuel covering
every segment's offset. -/
theorem fields_loop {ts : Array LToken} {K : Nat} :
    ∀ (segs : List FieldSeg) (acc : Array RawField) (i : Nat) (Ls : List Nat),
    (KL ts).drop i = segsToks segs ++ [.eof] → segs.length < Ls.length →
    (∀ s ∈ segs, s.Ok ∧ s.fuel ≤ K) →
    ∃ acc' i', frun (forIn Ls acc (flBody ts K)) i = .ok (acc', i') ∧
      (KL ts).drop i' = [.eof] ∧ ∃ lfs : List (Located (ModuleField Loc)),
        acc'.toList = acc.toList ++ lfs.map RawField.plain ∧
        lfs.map (relocLocatedField Loc.dummy) = segs.map FieldSeg.target
  | [], acc, i, a :: Ls, h, _, _ => by
    simp only [segsToks, List.flatMap_nil, List.nil_append] at h
    refine ⟨acc, i, ?_, h, [], by simp, rfl⟩
    rw [frun_forIn_cons]
    simp [flBody, frun_bind, frun_peek h, Parse.startsField?, frun_pure]
  | s :: segs, acc, i, a :: Ls, h, hl, hK => by
    obtain ⟨⟨⟨t, rest, ht, hsemi, hstart⟩, -, hcur⟩, hfuel⟩ := hK s (List.mem_cons_self ..)
    have h' : (KL ts).drop i = s.toks ++ (segsToks segs ++ [.eof]) := by
      rw [h, segsToks_cons, List.append_assoc]
    have h0 : (KL ts).drop i = t :: (rest ++ (segsToks segs ++ [.eof])) := by rw [h', ht]; rfl
    obtain ⟨k, hk⟩ : ∃ k, K = k + s.fuel := ⟨K - s.fuel, by omega⟩
    obtain ⟨lf, hmf, hv⟩ := hcur ts i k _ h'
    obtain ⟨acc', i', hrec, hi', lfs, hacc, hall⟩ := fields_loop segs (acc.push (.plain lf))
      (i + s.toks.length) Ls (fdrop_add h') (by simp at hl ⊢; omega)
      (fun e he => hK e (List.mem_cons_of_mem _ he))
    refine ⟨acc', i', ?_, hi', lf :: lfs, by rw [hacc]; simp, by simp [hv, hall]⟩
    rw [frun_forIn_cons]
    have hsemi' : (t == Token.semi) = false := by simpa using hsemi
    rw [← hk] at hmf
    simp only [flBody, frun_bind, frun_peek h0, hsemi', Bool.false_eq_true, ↓reduceIte, hstart,
      hmf, frun_pure, hrec]

theorem relocLocatedFields_eq_map (l : Loc) : ∀ fs : List (Located (ModuleField Loc)),
    relocLocatedFields l fs = fs.map (relocLocatedField l)
  | [] => rfl
  | f :: fs => by simp [relocLocatedFields, relocLocatedFields_eq_map l fs]

/-- **Production `parseTokens` over a field sequence.** -/
theorem parseTokens_fieldSeq {ts : Array LToken} {segs : List FieldSeg}
    (h : KL ts = segsToks segs ++ [.eof]) (hok : ∀ s ∈ segs, s.Ok) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = segs.map FieldSeg.target := by
  have hsz : ts.size = (segsToks segs).length + 1 := by
    have h1 := congrArg List.length h
    simp only [KL, List.length_map, Array.length_toList, List.length_append,
      List.length_singleton] at h1
    omega
  have hlen := length_le_segsToks segs hok
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  obtain ⟨acc', j, hloop, hj, lfs, hacc, hall⟩ :=
    fields_loop (ts := ts) (K := 64 * ts.size + 63) segs #[] 0 (List.range' 0 (ts.size + 1))
      (by simp [h]) (by simp; omega)
      (fun s hs => ⟨hok s hs, by
        have := (hok s hs).2.1; have := toks_le_segsToks segs s hs; omega⟩)
  obtain ⟨lt, he⟩ := frun_expect (w := "a module field or the end of the file") hj
  refine ⟨lfs, ?_, by rw [relocModule, relocLocatedFields_eq_map, hall]⟩
  have hfl : 64 * (ts.size + 1) = 64 * ts.size + 63 + 1 := by omega
  have hrun : frun (parseModule ts) 0 = .ok (lfs, j + 1) := by
    simp only [parseModule, frun_bind, hfl, fieldList_eq, Std.Legacy.Range.forIn_eq_forIn_range',
      hrs, hloop, liftE, hacc, List.nil_append, lowerFields,
      lowerFields_go_plain, List.reverse_nil, he, frun_pure]
  show (parseModule ts).run' 0 = _
  have : (parseModule ts).run' 0 = (frun (parseModule ts) 0).map Prod.fst := rfl
  rw [this, hrun]; rfl


/-! ## Global definitions -/

theorem frun_definition_global {ts : Array LToken} {i n s : Nat} {isMut : Bool} {x : String}
    {T : SType} {etoks : List Token} {ce : Nat} {et : Instr Loc} {r : List Token}
    (he : ExprCursor etoks ce et)
    (h : (KL ts).drop i = globalToks isMut x T etoks ++ r) :
    ∃ lx e sp, frun (definition ts (n + ce + 1) s []) i =
        .ok (⟨.global ⟨x, lx⟩ isMut (some T.full) e [], sp⟩, i + (globalToks isMut x T etoks).length) ∧
      relocInstr Loc.dummy e = et := by
  have h0 : (KL ts).drop i = mutTok isMut :: .ident x :: .colon :: .ident T.name :: .equal ::
      (etoks ++ .semi :: r) := by rw [h]; simp [globalToks]
  obtain ⟨ds, hds⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h0
  have h1 := fdrop_succ h0
  obtain ⟨lx, hx⟩ := frun_ident h1
  have h2 := fdrop_succ h1
  have h3 := fdrop_succ h2
  have hv := frun_valType h3
  have h4 := fdrop_succ h3
  obtain ⟨leq, heq⟩ := frun_expect (w := "'='") h4
  have h5 := fdrop_succ h4
  obtain ⟨e, kd, hex, hrel⟩ := he ts (i + 1 + 1 + 1 + 1 + 1) n r h5
  have h6 := fdrop_add h5
  obtain ⟨lsemi, hsemi⟩ := frun_expect (w := "';'") h6
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts ds (i + 1 + 1 + 1 + 1 + 1 + etoks.length + 1)
  refine ⟨lx, e, sp, ?_, hrel⟩
  have hlen : i + 1 + 1 + 1 + 1 + 1 + etoks.length + 1 = i + (globalToks isMut x T etoks).length := by
    simp [globalToks]; omega
  rw [← hlen]
  have hmt : (mutTok isMut == Token.let_) = isMut := by cases isMut <;> rfl
  cases isMut <;>
  · simp only [mutTok] at h0 htok hmt ⊢
    simp only [definition, frun_bind, hds, hpk, htok, ha, hx, frun_accept_yes h2, ↓reduceIte,
      frun_map, hv, heq, hex, hsemi, List.isEmpty_nil, hsp,
      frun_pure, hmt]

theorem fieldCursor_global {isMut : Bool} {x : String} {T : SType} {etoks : List Token} {ce : Nat}
    {et : Instr Loc} (he : ExprCursor etoks ce et) :
    FieldCursor (globalToks isMut x T etoks) (ce + 2) (globalTarget isMut x T et) := by
  intro ts i k r h
  have h0 : (KL ts).drop i = mutTok isMut :: .ident x :: .colon :: (.ident T.name :: .equal ::
      (etoks ++ .semi :: r)) := by rw [h]; simp [globalToks]
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨lx, e, sp, hdef, hrel⟩ := frun_definition_global (n := k) (s := s) (he := he) h
  refine ⟨⟨.global ⟨x, lx⟩ isMut (some T.full) e [], sp⟩, ?_, ?_⟩
  · have hf : k + (ce + 2) = (k + ce + 1) + 1 := by omega
    rw [hf]
    cases isMut <;>
    · simp only [mutTok] at h0
      simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2,
        frun_attrList_none (n := k + ce) h0 (by simp), hdef, frun_pure]
  · simp [relocLocatedField, relocField, globalTarget, relocIdent, relocValType, hrel,
      SType.full]
    cases T <;> rfl

theorem fieldSeg_global_ok {isMut : Bool} {x : String} {T : SType} {etoks : List Token} {ce : Nat}
    {et : Instr Loc} (he : ExprCursor etoks ce et) (hce : ce ≤ 64 * etoks.length) :
    (globalSeg isMut x T etoks ce et).Ok := by
  refine ⟨⟨mutTok isMut, _, rfl, by cases isMut <;> simp [mutTok], by cases isMut <;> rfl⟩, ?_,
    fieldCursor_global he⟩
  simp [globalSeg, globalToks]; omega


/-! ## Instances -/

theorem exprCursor_float_signed (neg : Bool) (mag : String) :
    ExprCursor (floatSignedKinds neg mag) 4 (signedFloat neg mag) := by
  intro ts i k r h
  obtain ⟨e, he, hr⟩ := expr_float_signed (n := k) h (Or.inl (by simp))
  exact ⟨e, .plain, he, hr⟩

theorem f64GlobalSeg_ok (isMut : Bool) (x : String) (neg : Bool) (mag : String) :
    (f64GlobalSeg isMut x neg mag).Ok :=
  fieldSeg_global_ok (exprCursor_float_signed neg mag) (by cases neg <;> simp [floatSignedKinds])

theorem constFnSeg_ok (i : Nat) (name : String) (b : BitVec 32) : (constFnSeg i name b).Ok := by
  refine ⟨⟨.sharp, _, rfl, by simp, rfl⟩, by simp [constFnSeg, fieldKinds]; omega, ?_⟩
  intro ts j k r h
  exact moduleField_fieldKinds (k := k) h

/-- **A mixed module**: any interleaving of `f64` globals and exported constant `i32` functions
parses, up to locations, to its fields in order. -/
theorem parseTokens_globalsFns {ts : Array LToken} {segs : List FieldSeg}
    (hs : ∀ s ∈ segs, (∃ isMut x neg mag, s = f64GlobalSeg isMut x neg mag) ∨
      (∃ i name b, s = constFnSeg i name b))
    (h : KL ts = segsToks segs ++ [.eof]) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = segs.map FieldSeg.target := by
  refine parseTokens_fieldSeq h (fun s hm => ?_)
  rcases hs s hm with ⟨isMut, x, neg, mag, rfl⟩ | ⟨i, name, b, rfl⟩
  · exact f64GlobalSeg_ok isMut x neg mag
  · exact constFnSeg_ok i name b

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
