module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestPreLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncLex.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestWatLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestWatLines
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockWatParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxField
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOneFuncText
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOneFuncLex

@[expose] public section

/-! # Proofs: a nested body's single-function module, lexed, bracketed and read back -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestWatModule

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open Silmaril.Formats.SExpEncoding.Wat Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxModule
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField

/-! ## Lexing and bracketing the module text -/

theorem sexpWatExec_oneFuncText_nest (t : Silmaril.Wasm.IntType)
    {words : Target.TInstr → List String} {is : List Target.TInstr} {ls : List Wat.Line}
    {ts : List SExp} (h : NestList words 1 is ls ts) {s : String}
    (hs : Wat.renderInstrs is 1 = .ok s) :
    sexpWatExec? .core3 (oneFuncText t s) = some (oneFuncWaxTree t ts) := by
  unfold sexpWatExec? lexExec?
  have hlen : (oneFuncText t s).toList.length = (headerText t).length + s.length + 2 := by
    simp [oneFuncText, String.length_toList]; omega
  have hl : ∀ m ≥ 3 + s.length + (headerText t).length, lexGo .core3 m (oneFuncText t s).toList =
      some (headerToks t ++ (elemToks ts ++ [.rp])) := by
    intro m hm
    have hb := NestWatLex.lex_renderInstrs_nest h hs [')', '\n'] [.rp] 3 OneFuncText.lex_close
    have := OneFuncLex.lex_headerText t _ _ (3 + s.length) hb m hm
    simpa [oneFuncText, String.toList_append, List.append_assoc] using this
  rw [hl ((oneFuncText t s).toList.length + 1) (by omega), OneFuncLex.doc_toks]
  simp only [Option.bind_some, bracketExec?, treesExec?]
  have hp : ∀ x ∈ [waxTypeTree t, listOf (waxFuncHead t ++ ts)], OpTreeWaxLex.Proper x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact proper_typeTree t
    · refine .list ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact proper_head t x hx
      · exact NestWatLex.proper_nestList h x hx
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks [waxTypeTree t, listOf (waxFuncHead t ++ ts)]).length + 1) (by omega)
  simp only [List.append_nil] at this
  rw [this]
  rfl

theorem sexpWatFullExec_oneFuncText_nest (t : Silmaril.Wasm.IntType)
    {words : Target.TInstr → List String} {is : List Target.TInstr} {ls : List Wat.Line}
    {ts : List SExp} (h : NestList words 1 is ls ts) {s : String}
    (hs : Wat.renderInstrs is 1 = .ok s) :
    sexpWatFullExec? .core3 (oneFuncText t s) = some (oneFuncWaxTree t ts) :=
  sexpWatFullExec?_of_bytes (sexpWatByteExec?_of_original (sexpWatExec_oneFuncText_nest t h hs))

/-! ## No signature hints -/

/-- Token runs with no signature hint: quiet tokens, `(result T)` lists, and `block` followed by
`(result T)` and an atom. -/
inductive HintFree : List SExp → Prop where
  | nil : HintFree []
  | tok {x : SExp} {xs : List SExp} (hq : Quiet x) (h : HintFree xs) : HintFree (x :: xs)
  | res (t : IntType) {xs : List SExp} (h : HintFree xs) :
      HintFree (listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] :: xs)
  | blk (t : IntType) {a : Atom} {r : List SExp}
      (h : HintFree (listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] :: .atom a :: r)) :
      HintFree (.atom (.sym "block") ::
        listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] :: .atom a :: r)

theorem quiet_result : Quiet (.atom (.sym "result")) := .inl ⟨_, rfl, by decide⟩

theorem quiet_typeWord (t : IntType) : Quiet (.atom (.sym (typeWord t))) :=
  .inl ⟨_, rfl, by cases t <;> decide⟩

theorem hints_result (R : IdCtx) (f : Nat) (t : IntType) :
    Source.syntaxTypeHintsFuel f R [.atom (.sym "result"), .atom (.sym (typeWord t))] = [] := by
  refine hints_quiet R f _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl)
  · exact quiet_result
  · exact quiet_typeWord t

theorem hints_hintFree (R : IdCtx) :
    ∀ (f : Nat) (xs : List SExp), HintFree xs → Source.syntaxTypeHintsFuel f R xs = []
  | 0, _, _ => by simp [Source.syntaxTypeHintsFuel]
  | _ + 1, [], _ => by simp [Source.syntaxTypeHintsFuel]
  | f + 1, x :: xs, h => by
    cases h with
    | tok hq h =>
      have ih := hints_hintFree R f xs h
      rcases hq with ⟨s, rfl, h1, h2, h3, h4, h5, h6⟩ | ⟨n, rfl⟩
      · simp [Source.syntaxTypeHintsFuel, ih, toList?, h1, h2, h3, h4, h5, h6]
      · simp [Source.syntaxTypeHintsFuel, ih, toList?]
    | res t h =>
      have ih := hints_hintFree R f xs h
      simp [-listOf_cons, Source.syntaxTypeHintsFuel, ih, toList?_listOf, hints_result]
    | @blk t a r h =>
      have ih := hints_hintFree R f _ h
      have hh := BlockWatParse.header_block t (.atom a :: r) (by simp)
      obtain ⟨⟨rs, prs⟩, hr, hv⟩ := Option.map_eq_some_iff.mp (BlockWatParse.results_block R t)
      change rs = _ at hv
      subst hv
      have hps : Source.concat? (Source.param? R)
          (BlockWatParse.blockHeader t (.atom a :: r)).params =
            some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
      have hrs : Source.concat? (Source.result? R)
          (BlockWatParse.blockHeader t (.atom a :: r)).results = some ⟨_, prs⟩ := hr
      simp only [listOf, List.foldr_cons, List.foldr_nil] at ih ⊢
      simp only [Source.syntaxTypeHintsFuel, ih, toList?]
      have hh' : Source.header? "block" (Formats.SExp2.cons (Silmaril.Wasm.Text.K "block")
          (((Formats.SExp2.atom (Atom.sym "result")).cons
            ((Formats.SExp2.atom (Atom.sym (typeWord t))).cons Formats.SExp2.nil)).cons
            ((Formats.SExp2.atom a).cons (listOf r)))) =
          some (BlockWatParse.blockHeader t (.atom a :: r)) := hh
      simp
      rw [hh']
      simp only [hps, hrs]
      simp [BlockWatParse.blockHeader]

theorem hintFree_append {a b : List SExp} (ha : HintFree a) (hb : HintFree b) :
    HintFree (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | tok hq _ ih => exact .tok hq ih
  | res t _ ih => exact .res t ih
  | blk t _ ih => exact .blk t ih

theorem classify_cases (cs : List Char) :
    (∃ s, classify cs = .sym s) ∨ ∃ n, classify cs = .id n := by
  unfold classify
  split
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem quiet_word {w : String} (hc : controlAtom (.atom (classify w.toList)) = false)
    (hi : classify w.toList ≠ .sym "call_indirect")
    (hr : classify w.toList ≠ .sym "return_call_indirect") : Quiet (.atom (classify w.toList)) := by
  rcases classify_cases w.toList with ⟨s, hcl⟩ | ⟨n, hcl⟩ <;> rw [hcl] at hc hi hr ⊢
  · refine .inl ⟨s, rfl, fun e => hi (by rw [e]), fun e => hr (by rw [e]), ?_, ?_, ?_, ?_⟩ <;>
      rintro rfl <;> simp [controlAtom] at hc
  · exact .inr ⟨n, rfl⟩

theorem hintFree_wordAtoms : ∀ ws : List String,
    (∀ w ∈ ws, controlAtom (.atom (classify w.toList)) = false) → NoIndirect (wordAtoms ws) →
      HintFree (wordAtoms ws)
  | [], _, _ => .nil
  | w :: ws, hc, hn => by
    have hw := hn (.atom (classify w.toList)) (by simp [wordAtoms])
    refine .tok (quiet_word (hc w (by simp)) (fun e => hw.1 (by rw [e]))
      (fun e => hw.2 (by rw [e]))) (hintFree_wordAtoms ws (fun v hv => hc v (by simp [hv])) ?_)
    intro x hx; exact hn x (by simp [wordAtoms] at hx ⊢; exact .inr hx)

mutual

theorem hintFree_nestAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} :
    NestAt words d i ls ts → NoIndirect ts → HintFree ts
  | .flat _ hc _, hn => hintFree_wordAtoms _ hc hn
  | .block t _ hb, hn => by
    have hbody := hintFree_nestList hb (fun x hx => hn x (by simp [hx]))
    have hend : HintFree (_ ++ [.atom (.sym "end")]) :=
      hintFree_append hbody (.tok (.inl ⟨"end", rfl, by decide⟩) .nil)
    rcases NestWatLines.nestList_head hb with e | ⟨s, tl, e⟩ <;> subst e
    · exact .blk t (.res t hend)
    · exact .blk t (.res t (by simpa using hend))

theorem hintFree_nestList {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp} :
    NestList words d is ls ts → NoIndirect ts → HintFree ts
  | .nil, _ => .nil
  | .cons hi his, hn =>
    hintFree_append (hintFree_nestAt hi fun x hx => hn x (List.mem_append_left _ hx))
      (hintFree_nestList his fun x hx => hn x (List.mem_append_right _ hx))

end

/-! ## `module?` and `parseSupported?`, with the hint fact as the premise -/

theorem hint_gen' (R : IdCtx) (t : IntType) (xs : List SExp) (hh : ∃ a r, xs = .atom a :: r)
    (hz : ∀ R, Source.syntaxTypeHints R xs = []) :
    Source.fieldHintAt R (listOf (waxFuncHead t ++ xs)) = ({ funcs := [some "f_0"] }, []) := by
  have hh' := header_gen t xs hh
  have hq' : Source.syntaxTypeHintsFuel (xs.foldl (fun n x => n + syntaxNodes x + 1) 1) R xs =
      [] := hz R
  obtain ⟨a, r, rfl⟩ := hh
  simp only [waxFuncHead, List.cons_append] at hh' ⊢
  simp only [Source.fieldHintAt, toList?_listOf, hh']
  have hi : Source.headed "import" (.atom a) = false := rfl
  simp only [Source.signatureHeader, funcHeader, Source.syntaxTypeHints, hi, hq',
    Bool.false_eq_true, ite_false, Option.isNone_some, List.nil_append]

theorem module_gen' (t : IntType) (xs : List SExp) (cd : List Instr)
    (hh : ∃ a r, xs = .atom a :: r) (hz : ∀ R, Source.syntaxTypeHints R xs = [])
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd) :
    (Source.module? (oneFuncWaxTree t xs)).map Subtype.val = some (treeMod t cd) := by
  obtain ⟨⟨_, hf⟩, hm, hv⟩ := Option.map_eq_some_iff.mp (moduleFields_gen t xs)
  cases hv
  simp only [Source.module?, hm, Option.bind_eq_bind, Option.bind_some]
  rw [bind_of_val (fields_gen_val _ t xs cd hh hx _ ?h1 ?f1)]
  case h1 =>
    simp only [List.map_cons, List.map_nil, hint_type, hint_gen' _ t xs hh hz,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, implicitTypes_nil]
    rfl
  case f1 => rfl
  rw [bind_of_val (fields_gen_val _ t xs cd hh hx _ ?h2 ?f2)]
  case h2 => exact refined_gen t cd
  case f2 => rfl
  split
  · split
    · split
      · split
        · rfl
        · exact absurd (startCount_gen t cd) ‹_›
      · exact absurd (ordered_gen t cd) ‹_›
    · exact absurd (refined_gen t cd ▸ OpTreeWaxContext.passCtx_ok t) ‹_›
  · exact absurd (refined_gen t cd).symm ‹_›

theorem parseSupported_gen' (t : IntType) (xs : List SExp) (cd : List Instr)
    (hh : ∃ a r, xs = .atom a :: r) (hz : ∀ R, Source.syntaxTypeHints R xs = [])
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd) :
    parseSupported? (oneFuncWaxTree t xs) = some (treeMod t cd) := by
  unfold parseSupported?
  rw [parseCanonical_gen]
  exact module_gen' t xs cd hh hz hx

/-! ## Composition for nested bodies -/

theorem nestList_cons_head {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) (hne : is ≠ []) : ∃ a r, ts = .atom a :: r := by
  cases h with
  | nil => exact absurd rfl hne
  | @cons _ _ _ _ _ _ ts' hi _ =>
    obtain ⟨s, tl, e⟩ := NestWatLines.nestAt_head hi
    exact ⟨.sym s, tl ++ ts', by simp [e]⟩

theorem syntaxTypeHints_nest {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) (hn : NoIndirect ts) (R : IdCtx) :
    Source.syntaxTypeHints R ts = [] :=
  hints_hintFree R _ ts (hintFree_nestList h hn)

theorem parseSupported_nest (t : IntType) {words : Target.TInstr → List String}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words 1 is ls ts) (hne : is ≠ []) (hn : NoIndirect ts) (cd : List Instr)
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J ts).map Subtype.val = some cd) :
    parseSupported? (oneFuncWaxTree t ts) = some (treeMod t cd) :=
  parseSupported_gen' t ts cd (nestList_cons_head h hne)
    (fun R => hints_hintFree R _ ts (hintFree_nestList h hn)) hx

theorem textCore_renderModule_nest (t : IntType) {words : Target.TInstr → List String}
    {body : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (hf : NestFixed body) (h : NestList words 1 body ls ts) (hne : body ≠ [])
    (hn : NoIndirect ts) (cd : List Instr)
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J ts).map Subtype.val = some cd)
    {txt : String} (hr : Wat.renderModule .plain (oneFuncLowered t body) = .ok txt) :
    CoreWat.textCore txt = some (treeMod t cd) := by
  rw [renderModule_oneFunc_nestList t hf h hne] at hr
  cases hr
  have hs := renderInstrs_nest h
  rw [CoreWat.textCore, sexpWatFullExec_oneFuncText_nest t h hs, Option.bind_some,
    parseSupported_nest t h hne hn cd hx]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestWatModule
