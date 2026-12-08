module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesSource
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeWatBody
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLayout
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLex
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatLayout
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFlatLineLex
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxContext
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxField
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWat

@[expose] public section

/-! # Proofs: `LCFn` bodies satisfy `MBody`, and the family's read-back

`LCFn` bodies read and write any local of their function and call other functions. Every
per-instruction fact is reused from merged lemmas:
* reads and writes of `$x_k`: `DWatModule.plain_get` / `plain_set`, `FlatLineLex.flatAt_localGet`,
  `DWatLayout.flatAt_localSet`;
* constants and operators: `FlatLineLex.flatAt_tconst` / `flatAt_op`,
  `CTreeSourceParse.plain_const`, `plain_op`;
* calls: `KTreesWatLayout.flatAt_call`, `KTreesSource.plain_call`.

* **Tokens** (`flatAtoms_body`): the body's printed words lex to `toks f`.
* **Cursors** (`lccursor`, `wcursor`, `wscursor`, `lcexpr`): structural induction over the
  tree and the write list. `Source.expr?`'s own budget covers the tokens (`foldl_ge`), so there is
  no fuel premise.
* **The interface** (`mBody_lcfn`): `f.toM` satisfies `MBody nf` with code `lcCode f`, when its
  calls are below `nf ≤ 2 ^ 32` (`2 + nl < 2 ^ 32` is `LCFn.bounded`).
* **The family** (`textCore_renderModule_lc`).

The resolver invariant for this family is 92b95e05's `Param/LCallResolve`; it is not proved
here.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc (pgroup_step pmap_prefix)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatModule
  (plain_get plain_set idx_atom classify_get classify_set)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LTreeWatBody (idx_eq)

variable {t : IntType} {n : Nat}

/-! ## Tokens -/

/-- A write's tokens: the tree's, then `local.set $x_k`. -/
def wToks (w : Fin n × LCTree t n) : List Silmaril.Wasm.Text.SExp :=
  w.2.srcToks ++ [.atom (.sym "local.set"), .atom (.id (Convert.localName w.1.val))]

/-- A write's Core code. -/
def wCode (w : Fin n × LCTree t n) : List Instr :=
  w.2.code ++ [.localSet ⟨Convert.idx w.1.val⟩]

/-- The body's tokens. -/
def toks (f : LCFn) : List Silmaril.Wasm.Text.SExp := f.ws.flatMap wToks ++ f.e.srcToks

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem flatAtoms_tcode : ∀ c : LCTree t n, flatAtoms mWords c.tcode = c.srcToks
  | .local k => LTreeWatBody.flatAtoms_ltcode (n := n) t (.local k)
  | .lit b => Param.flatAtoms_ktcode (KTree.lit (t := t) b)
  | .bin o a b => by
    have ha := flatAtoms_tcode a
    have hb := flatAtoms_tcode b
    simp only [flatAtoms] at ha hb
    simp only [flatAtoms, LCTree.tcode, List.flatMap_append, LCTree.srcToks, ha, hb]
    have hk : ∀ c ∈ (opKeyword t o).toList.head?, c ≠ '$' := by
      cases t <;> cases o <;> (try rename_i s; cases s) <;> decide
    simp [mWords, straightWords, KTreesSource.opKeyword_eq,
      KTreesSource.classify_sym (opKeyword t o) hk]
  | .call j a b => by
    have ha := flatAtoms_tcode a
    have hb := flatAtoms_tcode b
    simp only [flatAtoms] at ha hb
    simp only [flatAtoms, LCTree.tcode, List.flatMap_append, LCTree.srcToks, ha, hb]
    have h1 := KTreesWatLex.classify_dollar _ (KTreesWatLex.funcName_ne j)
    rw [← KTreesWatLex.idSpelling_funcName] at h1
    have h2 : classify ['c', 'a', 'l', 'l'] = .sym "call" := by decide
    simp only [mWords, tcall, Wat.idx]
    simp [h1, h2]

theorem flatAtoms_append (A B : List Target.TInstr) :
    flatAtoms mWords (A ++ B) = flatAtoms mWords A ++ flatAtoms mWords B := by
  unfold flatAtoms
  exact List.flatMap_append

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem flatAtoms_write (w : Fin n × LCTree t n) :
    flatAtoms mWords (w.2.tcode ++ [.localSet (.id (Convert.localName w.1.val))]) = wToks w := by
  rw [flatAtoms_append, flatAtoms_tcode]
  simp [wToks, flatAtoms, mWords, idx_atom, classify_set]

theorem flatAtoms_body (f : LCFn) : flatAtoms mWords (lcTcode f) = toks f := by
  have hws : flatAtoms mWords
      (f.ws.flatMap fun w => w.2.tcode ++ [.localSet (.id (Convert.localName w.1.val))]) =
        f.ws.flatMap wToks := by
    unfold flatAtoms
    rw [List.flatMap_assoc]
    exact List.flatMap_congr fun w _ => flatAtoms_write w
  rw [lcTcode, toks, flatAtoms_append, hws, flatAtoms_tcode]

/-! ## The cursors -/

theorem code_length_le : ∀ c : LCTree t n, c.code.length ≤ c.srcToks.length
  | .local _ => by simp [LCTree.code, LCTree.srcToks]
  | .lit _ => by simp [LCTree.code, LCTree.srcToks]
  | .bin _ a b => by
    have := code_length_le a
    have := code_length_le b
    simp only [LCTree.code, LCTree.srcToks, List.length_append, List.length_singleton]
    omega
  | .call _ a b => by
    have := code_length_le a
    have := code_length_le b
    simp only [LCTree.code, LCTree.srcToks, List.length_append, List.length_cons,
      List.length_nil]
    omega

/-- **The tree cursor** with locals `x_0, …, x_{n-1}` and functions `f_0, …, f_{nf-1}`. -/
theorem lccursor (I : IdCtx) (h : I.locals = localNames n) (hn32 : n ≤ 2 ^ 32) (nf : Nat)
    (hF : I.funcs = kFuncNames nf) (hnf : nf ≤ 2 ^ 32) :
    ∀ (c : LCTree t n), c.callsBelow nf = true → ∀ (f : Nat) (rest : List Text.SExp),
      c.srcToks.length ≤ f →
      (Source.exprFuel? f I (c.srcToks ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - c.code.length) I rest).map fun d => c.code ++ d.1
  | .local k, _, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [LCTree.srcToks] at hf; omega⟩
    rw [show (LCTree.local (t := t) k).srcToks ++ rest = .atom (.sym "local.get") ::
      ([.atom (.id (Convert.localName k.val))] ++ rest) from rfl,
      pgroup_step f' I "local.get" _ rest _ (by decide)
        (plain_get I n k.val h k.isLt hn32 rest)]
    simp [LCTree.code, idx_eq (show k.val < 2 ^ 32 by omega)]
  | .lit b, _, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [LCTree.srcToks] at hf; omega⟩
    rw [show (LCTree.lit (n := n) b).srcToks ++ rest = .atom (.sym (constKw t)) ::
      ([.atom (.sym (Literal.intSpelling b))] ++ rest) from rfl,
      pgroup_step f' I (constKw t) _ rest _ (CTreeSourceParse.constKw_ne t)
        (CTreeSourceParse.plain_const I t b rest)]
    simp [LCTree.code]
  | .bin o a b, hc, f, rest, hf => by
    simp only [LCTree.callsBelow, Bool.and_eq_true] at hc
    have hla := code_length_le a
    have hlb := code_length_le b
    simp only [LCTree.srcToks, List.length_append, List.length_singleton] at hf
    have e1 : (LCTree.bin o a b).srcToks ++ rest =
        a.srcToks ++ (b.srcToks ++ (.atom (.sym (opKeyword t o)) :: rest)) := by
      simp [LCTree.srcToks]
    rw [e1, lccursor I h hn32 nf hF hnf a hc.1 f _ (by omega), pmap_prefix,
      lccursor I h hn32 nf hF hnf b hc.2 (f - a.code.length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - a.code.length - b.code.length = g + 1 :=
      ⟨f - a.code.length - b.code.length - 1, by omega⟩
    rw [hg, pmap_prefix (pre := b.code),
      show (.atom (.sym (opKeyword t o)) :: rest : List Text.SExp) =
        .atom (.sym (opKeyword t o)) :: ([] ++ rest) from rfl,
      pgroup_step g I (opKeyword t o) [] rest _ (OpTreeSourceParse.opKeyword_ne t o)
        (Decompile.Param.plain_op I t o rest)]
    have e2 : f - (LCTree.bin o a b).code.length = g := by
      simp only [LCTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [LCTree.code]
  | .call j a b, hc, f, rest, hf => by
    simp only [LCTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hla := code_length_le a
    have hlb := code_length_le b
    simp only [LCTree.srcToks, List.length_append, List.length_cons, List.length_nil] at hf
    have e1 : (LCTree.call j a b).srcToks ++ rest =
        a.srcToks ++ (b.srcToks ++ (.atom (.sym "call") ::
          ([.atom (.id (Convert.funcName j))] ++ rest))) := by
      simp [LCTree.srcToks]
    rw [e1, lccursor I h hn32 nf hF hnf a hc.1.2 f _ (by omega), pmap_prefix,
      lccursor I h hn32 nf hF hnf b hc.2 (f - a.code.length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - a.code.length - b.code.length = g + 1 :=
      ⟨f - a.code.length - b.code.length - 1, by omega⟩
    rw [hg, pmap_prefix (pre := b.code),
      pgroup_step g I "call" _ rest _ (by decide)
        (KTreesSource.plain_call I nf j hF hc.1.1 hnf rest)]
    have e2 : f - (LCTree.call j a b).code.length = g := by
      simp only [LCTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [LCTree.code]

theorem wCode_length (w : Fin n × LCTree t n) : (wCode w).length ≤ (wToks w).length := by
  have := code_length_le w.2
  simp [wCode, wToks]; omega

/-- **The write cursor.** -/
theorem wcursor (I : IdCtx) (h : I.locals = localNames n) (hn32 : n ≤ 2 ^ 32) (nf : Nat)
    (hF : I.funcs = kFuncNames nf) (hnf : nf ≤ 2 ^ 32) (w : Fin n × LCTree t n)
    (hc : w.2.callsBelow nf = true) (f : Nat) (rest : List Text.SExp)
    (hf : (wToks w).length ≤ f) :
    (Source.exprFuel? f I (wToks w ++ rest)).map Subtype.val =
      (Source.exprFuel? (f - (wCode w).length) I rest).map fun d => wCode w ++ d.1 := by
  have hla := code_length_le w.2
  simp only [wToks, List.length_append, List.length_cons, List.length_nil] at hf
  rw [show wToks w ++ rest = w.2.srcToks ++ (.atom (.sym "local.set") ::
      ([.atom (.id (Convert.localName w.1.val))] ++ rest)) by simp [wToks],
    lccursor I h hn32 nf hF hnf w.2 hc f _ (by omega), pmap_prefix]
  obtain ⟨g, hg⟩ : ∃ g, f - w.2.code.length = g + 1 := ⟨f - w.2.code.length - 1, by omega⟩
  rw [hg, pgroup_step g I "local.set" _ rest _ (by decide)
    (plain_set I n w.1.val h w.1.isLt hn32 rest)]
  have e2 : f - (wCode w).length = g := by
    simp only [wCode, List.length_append, List.length_singleton]; omega
  rw [e2]
  cases Source.exprFuel? g I rest <;>
    simp [wCode, idx_eq (show w.1.val < 2 ^ 32 by omega)]

/-- **The writes' cursor.** -/
theorem wscursor (I : IdCtx) (h : I.locals = localNames n) (hn32 : n ≤ 2 ^ 32) (nf : Nat)
    (hF : I.funcs = kFuncNames nf) (hnf : nf ≤ 2 ^ 32) :
    ∀ (ws : List (Fin n × LCTree t n)), (∀ w ∈ ws, w.2.callsBelow nf = true) →
      ∀ (f : Nat) (rest : List Text.SExp), (ws.flatMap wToks).length ≤ f →
      (Source.exprFuel? f I (ws.flatMap wToks ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - (ws.flatMap wCode).length) I rest).map
          fun d => ws.flatMap wCode ++ d.1
  | [], _, f, rest, _ => by
    rw [show ([] : List (Fin n × LCTree t n)).flatMap wToks ++ rest = rest from rfl]
    simp only [List.flatMap_nil, List.length_nil, Nat.sub_zero, List.nil_append]
  | w :: ws, hws, f, rest, hf => by
    have hw := wCode_length w
    simp only [List.flatMap_cons, List.length_append] at hf ⊢
    rw [show (w :: ws).flatMap wToks ++ rest = wToks w ++ (ws.flatMap wToks ++ rest) by simp,
      wcursor I h hn32 nf hF hnf w (hws w (by simp)) f _ (by omega), pmap_prefix,
      wscursor I h hn32 nf hF hnf ws (fun v hv => hws v (List.mem_cons_of_mem _ hv))
        (f - (wCode w).length) rest (by omega)]
    rw [show f - (wCode w).length - (ws.flatMap wCode).length =
      f - ((wCode w).length + (ws.flatMap wCode).length) by omega]
    cases Source.exprFuel? (f - ((wCode w).length + (ws.flatMap wCode).length)) I rest <;> simp

theorem wsCode_length :
    ∀ ws : List (Fin n × LCTree t n), (ws.flatMap wCode).length ≤ (ws.flatMap wToks).length
  | [] => le_refl _
  | w :: ws => by
    have := wCode_length w
    have := wsCode_length ws
    simp only [List.flatMap_cons, List.length_append]; omega

theorem callsBelow_ws {nf : Nat} {f : LCFn} (hc : f.callsBelow nf = true) :
    ∀ w ∈ f.ws, w.2.callsBelow nf = true := by
  simp only [LCFn.callsBelow, Bool.and_eq_true, List.all_eq_true] at hc
  exact hc.1

theorem callsBelow_e {nf : Nat} {f : LCFn} (hc : f.callsBelow nf = true) :
    f.e.callsBelow nf = true := by
  simp only [LCFn.callsBelow, Bool.and_eq_true] at hc
  exact hc.2

theorem code_eq (f : LCFn) : lcCode f = f.ws.flatMap wCode ++ f.e.code := rfl

open OpTreeSourceParse in
/-- **The body read**: `Source.expr?` reads the body's tokens as exactly `lcCode f`. -/
theorem lcexpr (I : IdCtx) (f : LCFn) (hI : I.locals = localNames (2 + f.nl))
    (nf : Nat) (hF : I.funcs = kFuncNames nf) (hnf : nf ≤ 2 ^ 32)
    (hc : f.callsBelow nf = true) :
    (Source.expr? I (toks f)).map Subtype.val = some (lcCode f) := by
  have hn : 2 + f.nl ≤ 2 ^ 32 := by have := f.bounded; omega
  unfold Source.expr?
  have hFo := foldl_ge (toks f) 1
  have hl := wsCode_length f.ws
  have hle := code_length_le f.e
  set F := (toks f).foldl (fun n x => n + syntaxNodes x + 1) 1
  have hlen : (toks f).length = (f.ws.flatMap wToks).length + f.e.srcToks.length := by
    simp [toks]
  rw [toks, wscursor I hI hn nf hF hnf f.ws (callsBelow_ws hc) F _ (by omega), pmap_prefix,
    show f.e.srcToks = f.e.srcToks ++ [] by simp,
    lccursor I hI hn nf hF hnf f.e (callsBelow_e hc) _ [] (by omega)]
  obtain ⟨g, hg⟩ : ∃ g, F - (f.ws.flatMap wCode).length - f.e.code.length = g + 1 :=
    ⟨F - (f.ws.flatMap wCode).length - f.e.code.length - 1, by omega⟩
  rw [hg, show Source.exprFuel? (g + 1) I [] = some ⟨[], .nil⟩ by rw [Source.exprFuel?]]
  simp only [Option.map_some, List.append_nil, code_eq]

/-! ## Printer facts -/

theorem flat_tcode (hn : n ≤ 10 ^ 20) (nf : Nat) (hnf : nf ≤ 10 ^ 20) :
    ∀ c : LCTree t n, c.callsBelow nf = true → ∀ i ∈ c.tcode, FlatAt 1 i (mWords i)
  | .local k, _, i, hi => by
    simp only [LCTree.tcode, List.mem_singleton] at hi
    subst hi
    have h := DWatLayout.local_word k.val (by omega)
    exact FlatLineLex.flatAt_localGet 1 _ h.1 (by have := h.2; simp [Wat.margin]; omega)
  | .lit b, _, i, hi => by
    simp only [LCTree.tcode, List.mem_singleton] at hi
    subst hi
    exact FlatLineLex.flatAt_tconst 1 t b (by simp [Wat.margin])
  | .bin o a b, hc, i, hi => by
    simp only [LCTree.callsBelow, Bool.and_eq_true] at hc
    simp only [LCTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact flat_tcode hn nf hnf a hc.1 i hi
    · exact flat_tcode hn nf hnf b hc.2 i hi
    · exact FlatLineLex.flatAt_op 1 (by omega) t o
  | .call j a b, hc, i, hi => by
    simp only [LCTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [LCTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact flat_tcode hn nf hnf a hc.1.2 i hi
    · exact flat_tcode hn nf hnf b hc.2 i hi
    · have hw := KTreesWatLayout.call_word j (by omega)
      exact KTreesWatLayout.flatAt_call 1 _ hw.1 (by have := hw.2; simp [Wat.margin]; omega)

theorem flat_body (f : LCFn) (nf : Nat) (hnf : nf ≤ 2 ^ 32)
    (hc : f.callsBelow nf = true) : ∀ i ∈ lcTcode f, FlatAt 1 i (mWords i) := by
  have hb := f.bounded
  have h20 : (2 : Nat) ^ 32 ≤ 10 ^ 20 := by decide
  intro i hi
  simp only [lcTcode, List.mem_append, List.mem_flatMap, List.mem_singleton] at hi
  rcases hi with ⟨w, hw, hi | rfl⟩ | hi
  · exact flat_tcode (by omega) nf (by omega) w.2 (callsBelow_ws hc w hw) i hi
  · have h := DWatLayout.local_word w.1.val (by omega)
    exact DWatLayout.flatAt_localSet 1 _ h.1 (by have := h.2; simp [Wat.margin]; omega)
  · exact flat_tcode (by omega) nf (by omega) f.e (callsBelow_e hc) i hi

theorem fixed_tcode : ∀ c : LCTree t n, BodyFixed c.tcode
  | .local _ => bodyFixed_localGet _
  | .lit _ => bodyFixed_const _
  | .bin _ a b =>
    bodyFixed_append (bodyFixed_append (fixed_tcode a) (fixed_tcode b)) (bodyFixed_binOp _)
  | .call _ a b =>
    bodyFixed_append (bodyFixed_append (fixed_tcode a) (fixed_tcode b))
      (KTreesWatLayout.bodyFixed_call _)

theorem fixed_body (f : LCFn) : BodyFixed (lcTcode f) := by
  refine bodyFixed_append ?_ (fixed_tcode f.e)
  induction f.ws with
  | nil => exact bodyFixed_nil
  | cons w ws ih =>
    rw [List.flatMap_cons]
    exact bodyFixed_append (bodyFixed_append (fixed_tcode _) (bodyFixed_localSet _)) ih

theorem body_ne (f : LCFn) : lcTcode f ≠ [] := by
  have : f.e.tcode ≠ [] := by cases f.e <;> simp [LCTree.tcode]
  simp [lcTcode, this]

open OpTreeWaxContext in
theorem srcToks_quiet : ∀ c : LCTree t n, ∀ x ∈ c.srcToks, Quiet x
  | .local _, x, hx => by
    simp only [LCTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl ⟨_, rfl, by decide⟩
    · exact .inr ⟨_, rfl⟩
  | .lit b, x, hx => by
    simp only [LCTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl ⟨_, rfl, by cases t <;> decide⟩
    · exact CTreeWaxField.spelling_quiet b
  | .bin o a b, x, hx => by
    simp only [LCTree.srcToks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with (hx | hx) | rfl
    · exact srcToks_quiet a x hx
    · exact srcToks_quiet b x hx
    · exact opKeyword_quiet t o
  | .call j a b, x, hx => by
    simp only [LCTree.srcToks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with (hx | hx) | rfl | rfl
    · exact srcToks_quiet a x hx
    · exact srcToks_quiet b x hx
    · exact .inl ⟨_, rfl, by decide⟩
    · exact .inr ⟨_, rfl⟩

open OpTreeWaxContext in
theorem toks_quiet (f : LCFn) : ∀ x ∈ toks f, Quiet x := by
  intro x hx
  simp only [toks, wToks, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨w, -, (hx | rfl | rfl)⟩ | hx
  · exact srcToks_quiet w.2 x hx
  · exact .inl ⟨_, rfl, by decide⟩
  · exact .inr ⟨_, rfl⟩
  · exact srcToks_quiet f.e x hx

/-! ## The interface -/

/-- **`f.toM` satisfies the body interface**, with code `lcCode f`. -/
theorem mBody_lcfn (nf : Nat) (f : LCFn) (hnf : nf ≤ 2 ^ 32) (hc : f.callsBelow nf = true) :
    MBody nf f.toM (lcCode f) where
  bounded := f.bounded
  flat := flat_body f nf hnf hc
  fixed := fixed_body f
  ne := body_ne f
  hints := fun R => by
    show Source.syntaxTypeHints R (flatAtoms mWords (lcTcode f)) = []
    rw [flatAtoms_body]
    exact OpTreeWaxContext.hints_quiet R _ _ (toks_quiet f)
  read := fun I hI hF => by
    show (Source.expr? I (flatAtoms mWords (lcTcode f))).map Subtype.val = some (lcCode f)
    rw [flatAtoms_body]
    exact lcexpr I f hI nf hF hnf hc

/-! ## The family -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWat (readC readC_of)

theorem length_lcFns (fs : List (String × LCFn)) : (lcFns fs).length = fs.length := by
  simp [lcFns]

theorem callsBelow_of_callsOk (ws : List IntType) :
    ∀ c : LCTree t n, c.callsOk ws = true → c.callsBelow ws.length = true
  | .local _, _ => rfl
  | .lit _, _ => rfl
  | .bin _ a b, h => by
    simp only [LCTree.callsOk, Bool.and_eq_true] at h
    simp [LCTree.callsBelow, callsBelow_of_callsOk ws a h.1, callsBelow_of_callsOk ws b h.2]
  | .call j a b, h => by
    simp only [LCTree.callsOk, Bool.and_eq_true, beq_iff_eq] at h
    have hj : j < ws.length := by
      by_contra hj
      rw [List.getElem?_eq_none (by omega)] at h
      exact absurd h.1.1 (by simp)
    simp [LCTree.callsBelow, hj, callsBelow_of_callsOk ws a h.1.2, callsBelow_of_callsOk ws b h.2]

/-- Typed calls imply that every call is below the number of functions. -/
theorem callsBelow_of_lcCallsOk (fs : List (String × LCFn)) (h : lcCallsOk fs = true) :
    ∀ p ∈ fs, p.2.callsBelow fs.length = true := by
  intro p hp
  have hp' := List.all_eq_true.mp h p hp
  simp only [LCFn.callsOk, Bool.and_eq_true, List.all_eq_true] at hp'
  have hl : (fs.map fun q => q.2.t).length = fs.length := by simp
  simp only [LCFn.callsBelow, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [← hl]; exact callsBelow_of_callsOk _ w.2 (hp'.1 w hw)
  · rw [← hl]; exact callsBelow_of_callsOk _ p.2.e hp'.2

theorem mBody_lcFns (fs : List (String × LCFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) :
    ∀ p ∈ lcFns fs, MBody (lcFns fs).length p.2 (readC (lcFns fs).length p.2) := by
  intro p hp
  simp only [lcFns, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hm := mBody_lcfn fs.length q.2 hlen (hc q hq)
  rw [length_lcFns, readC_of hm]
  exact hm

theorem multiMod_lcFns (fs : List (String × LCFn)) (C : MFn → List Instr)
    (hC : ∀ p ∈ fs, C p.2.toM = (lcCode p.2)) : multiMod (lcFns fs) C = lcMod fs := by
  simp only [multiMod, lcMod, lcFns, List.map_map, List.zipIdx_map,
    Silmaril.Wasm.Module.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun p hp => ?_, rfl⟩
  dsimp only [Function.comp_apply]
  rw [hC p hp]
  rfl

theorem readC_lcFns (fs : List (String × LCFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) :
    ∀ p ∈ fs, readC (lcFns fs).length p.2.toM = (lcCode p.2) := by
  intro p hp
  rw [length_lcFns]
  exact readC_of (mBody_lcfn fs.length p.2 hlen (hc p hp))

theorem textCore_renderModule_lc (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) :
    ∃ txt, Wat.renderModule .plain (multiLowered (lcFns fs)) = .ok txt ∧
      CoreWat.textCore txt = some (lcMod fs) := by
  have hn' : ∀ p ∈ lcFns fs, p.1.toUTF8.size < 2 ^ 32 := by
    intro p hp
    simp only [lcFns, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hn q hq
  obtain ⟨txt, h1, h2⟩ := MultiFnWat.textCore_renderModule_multiLowered (lcFns fs) _
    (by rw [length_lcFns]; exact hlen) hn' (mBody_lcFns fs (Nat.le_of_lt hlen) hc)
  refine ⟨txt, h1, ?_⟩
  rw [h2, multiMod_lcFns fs _ (readC_lcFns fs (Nat.le_of_lt hlen) hc)]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallWat
