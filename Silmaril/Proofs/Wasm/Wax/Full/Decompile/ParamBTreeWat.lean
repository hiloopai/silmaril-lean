module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestWatLines
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFlatLineLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeSourceParse

@[expose] public section

/-! # Proofs: the block subprofile's lowered target, printed and read back -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines

/-! ## Shape -/

theorem btLowered_eq (t : IntType) (e : BTree) :
    btLowered t e = oneFuncLowered t (btTcode t e) := by
  cases t <;> rfl

theorem bMod_eq (t : IntType) (e : BTree) : bMod t e = treeMod t ((e.toE t).code) := by
  cases t <;> rfl

theorem btTcode_ne (t : IntType) : ∀ e : BTree, btTcode t e ≠ []
  | .local _ => by simp [btTcode]
  | .bin _ _ _ => by simp [btTcode]
  | .blk _ => by simp [btTcode]

/-! ## Tokens -/

theorem flatAtoms_single (i : Target.TInstr) :
    flatAtoms straightWords [i] = wordAtoms (straightWords i) := by
  simp [flatAtoms, wordAtoms]

theorem wordAtoms_leaf (t : IntType) (k : Fin 2) :
    wordAtoms (straightWords (.localGet (.id (Decompile.Convert.localName k.val)))) =
      [.atom (.sym "local.get"), .atom (.id (Decompile.Convert.localName k.val))] := by
  have h := Decompile.Param.flatAtoms_optree t (.param k)
  rw [Decompile.Param.waxBody_eq_srcToks] at h
  simpa [OpTree.tcode, flatAtoms_single, OpTree.srcToks] using h

theorem wordAtoms_op (t : IntType) (o : IntBinOp) :
    wordAtoms (straightWords (.binOp (tnum t o))) = [.atom (.sym (opKeyword t o))] := by
  have h := Decompile.Param.flatAtoms_optree t (.bin o (.param 0) (.param 0))
  rw [Decompile.Param.waxBody_eq_srcToks] at h
  have hl := wordAtoms_leaf t 0
  simp only [wordAtoms, Fin.val_zero] at hl ⊢
  simp only [OpTree.tcode, OpTree.srcToks, flatAtoms, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Fin.val_zero] at h
  rw [hl] at h
  simpa using h

theorem btToks_head (t : IntType) : ∀ e : BTree, ∃ s tl, btToks t e = .atom (.sym s) :: tl
  | .local _ => ⟨_, _, rfl⟩
  | .bin o a b => by
    obtain ⟨s, tl, h⟩ := btToks_head t a
    exact ⟨s, tl ++ (btToks t b ++ [.atom (.sym (opKeyword t o))]), by simp [btToks, h]⟩
  | .blk _ => ⟨_, _, rfl⟩

theorem code_length (t : IntType) :
    ∀ e : BTree, ((e.toE t).code).length + 1 ≤ (btToks t e).length
  | .local _ => by simp [BTree.toE, ETree.code, btToks]
  | .bin _ a b => by
    have ha := code_length t a
    have hb := code_length t b
    simp only [BTree.toE, ETree.code, btToks, List.length_append, List.length_singleton]
    omega
  | .blk _ => by simp [BTree.toE, ETree.code, btToks]

theorem controlAtom_opKeyword (t : IntType) (o : IntBinOp) :
    controlAtom (.atom (.sym (opKeyword t o))) = false := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> decide

theorem balanced_bt (t : IntType) : ∀ e : BTree, Balanced (btToks t e)
  | .local _ => .tok (by decide) (.tok (by simp [controlAtom]) .nil)
  | .bin o a b =>
    balanced_append (balanced_append (balanced_bt t a) (balanced_bt t b))
      (.tok (controlAtom_opKeyword t o) .nil)
  | .blk e => by
    simpa [btToks] using Balanced.group (kw := "block") (xs := []) (Or.inl rfl)
      (.tok (controlAtom_result t) (balanced_bt t e)) .nil

/-! ## The body cursor -/

theorem leaf_step (f : Nat) (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (k : Fin 2) (rest : List SExp) :
    (Source.exprFuel? (f + 1) I (btToks t (.local k) ++ rest)).map Subtype.val =
      (Source.exprFuel? f I rest).map fun d => ((BTree.local k).toE t).code ++ d.1 := by
  rw [show btToks t (.local k) ++ rest = .atom (.sym "local.get") ::
      ([.atom (.id (Decompile.Convert.localName k.val))] ++ rest) from rfl,
    OpTreeWaxFunc.pgroup_step f I "local.get" _ rest _ (by decide) (plain_leaf I h t k rest)]
  have hk : (k : Nat) % 4294967296 = k := Nat.mod_eq_of_lt (by omega)
  simp [BTree.toE, ETree.code, Decompile.Convert.idx, hk]

theorem op_step (f : Nat) (I : IdCtx) (t : IntType) (o : IntBinOp) (rest : List SExp) :
    (Source.exprFuel? (f + 1) I (.atom (.sym (opKeyword t o)) :: rest)).map Subtype.val =
      (Source.exprFuel? f I rest).map fun d => .intBinOp t o :: d.1 := by
  rw [show (.atom (.sym (opKeyword t o)) :: rest : List SExp) =
      .atom (.sym (opKeyword t o)) :: ([] ++ rest) from rfl,
    OpTreeWaxFunc.pgroup_step f I (opKeyword t o) [] rest _ (OpTreeSourceParse.opKeyword_ne t o)
      (plain_op I t o rest)]

theorem exprFuel_nil (f : Nat) (I : IdCtx) :
    Source.exprFuel? (f + 1) I [] = some ⟨[], .nil⟩ := by
  rw [Source.exprFuel?]

/-- **The cursor**: a tree's body tokens read as its code, then the rest, in every context whose
locals are `x_0`, `x_1`, when the rest does not start with an identifier. -/
theorem btcursor (t : IntType) :
    ∀ (e : BTree) (I : IdCtx), I.locals = [some "x_0", some "x_1"] →
      ∀ (f : Nat) (rest : List SExp), (∀ n tail, rest ≠ .atom (.id n) :: tail) →
        (btToks t e).length ≤ f →
        (Source.exprFuel? f I (btToks t e ++ rest)).map Subtype.val =
          (Source.exprFuel? (f - ((e.toE t).code).length) I rest).map
            fun d => (e.toE t).code ++ d.1
  | .local k, I, h, f, rest, _, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [btToks] at hf; omega⟩
    rw [leaf_step f' I h t k rest]
    simp [BTree.toE, ETree.code]
  | .bin o a b, I, h, f, rest, hrest, hf => by
    have hla := code_length t a
    have hlb := code_length t b
    simp only [btToks, List.length_append, List.length_singleton] at hf
    have e1 : btToks t (.bin o a b) ++ rest =
        btToks t a ++ (btToks t b ++ (.atom (.sym (opKeyword t o)) :: rest)) := by
      simp [btToks]
    have hrb : ∀ n tail, btToks t b ++ (.atom (.sym (opKeyword t o)) :: rest) ≠
        .atom (.id n) :: tail := by
      obtain ⟨s, tl, hb⟩ := btToks_head t b
      intro n tail; simp [hb]
    have hro : ∀ n tail, (.atom (.sym (opKeyword t o)) :: rest : List SExp) ≠
        .atom (.id n) :: tail := by
      intro n tail; simp
    rw [e1, btcursor t a I h f _ hrb (by omega), OpTreeWaxFunc.pmap_prefix,
      btcursor t b I h (f - ((a.toE t).code).length) _ hro (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - ((a.toE t).code).length - ((b.toE t).code).length = g + 1 :=
      ⟨f - ((a.toE t).code).length - ((b.toE t).code).length - 1, by omega⟩
    rw [hg, OpTreeWaxFunc.pmap_prefix (pre := (b.toE t).code), op_step g I t o rest]
    have e2 : f - (((BTree.bin o a b).toE t).code).length = g := by
      simp only [BTree.toE, ETree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [BTree.toE, ETree.code]
  | .blk e, I, h, f, rest, hrest, hf => by
    have hle := code_length t e
    simp only [btToks, List.length_cons, List.length_append] at hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    have hI : ({ I with labels := none :: I.labels } : IdCtx).locals =
        [some "x_0", some "x_1"] := h
    have hb := btcursor t e { I with labels := none :: I.labels } hI g [] (by simp) (by omega)
    rw [List.append_nil] at hb
    obtain ⟨g', hg'⟩ : ∃ g', g - ((e.toE t).code).length = g' + 1 :=
      ⟨g - ((e.toE t).code).length - 1, by omega⟩
    rw [hg', exprFuel_nil] at hb
    have hbal : Balanced (btToks t e) := balanced_bt t e
    have hhd : ∀ x ∈ (btToks t e).head?, ∃ a, x = .atom a := by
      obtain ⟨s, tl, he⟩ := btToks_head t e
      simp [he]
    have := exprFuel_block I t ((e.toE t).code) rest g hbal hhd hrest (by simpa using hb)
    rw [show btToks t (.blk e) ++ rest =
      .atom (.sym "block") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (btToks t e ++ [.atom (.sym "end")]) ++ rest by simp [btToks], this]
    simp [BTree.toE, ETree.code]

/-- **The body read** (`hx`): `Source.expr?` reads a tree's tokens as its code. -/
theorem expr_bt (t : IntType) (e : BTree) (J : IdCtx) (h : J.locals = [some "x_0", some "x_1"]) :
    (Source.expr? J (btToks t e)).map Subtype.val = some ((e.toE t).code) := by
  unfold Source.expr?
  have hF := OpTreeSourceParse.foldl_ge (btToks t e) 1
  have hl := code_length t e
  have := btcursor t e J h ((btToks t e).foldl (fun n x => n + syntaxNodes x + 1) 1) []
    (by simp) (by omega)
  rw [List.append_nil] at this
  rw [this]
  obtain ⟨g, hg⟩ : ∃ g, (btToks t e).foldl (fun n x => n + syntaxNodes x + 1) 1 -
      ((e.toE t).code).length = g + 1 :=
    ⟨(btToks t e).foldl (fun n x => n + syntaxNodes x + 1) 1 - ((e.toE t).code).length - 1,
      by omega⟩
  rw [hg, exprFuel_nil]
  simp

/-! ## Layout, pre-layout and hints -/

theorem nestAt_leaf (d : Nat) (hd : d ≤ 30) (k : Fin 2) :
    NestAt straightWords d (.localGet (.id (Decompile.Convert.localName k.val)))
      [⟨d, flatText (straightWords (.localGet (.id (Decompile.Convert.localName k.val))))⟩]
      (wordAtoms (straightWords (.localGet (.id (Decompile.Convert.localName k.val))))) := by
  refine .flat (FlatLineLex.flatAt_leaf d hd k) ?_ ?_
  · intro w hw
    simp only [straightWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · decide
    · obtain ⟨cs, hcs⟩ := idx_dollar k.val
      rw [hcs]; exact controlAtom_dollar cs
  · intro w hw
    simp only [straightWords, List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw; decide

theorem nestAt_op (d : Nat) (hd : d ≤ 34) (t : IntType) (o : IntBinOp) :
    NestAt straightWords d (.binOp (tnum t o))
      [⟨d, flatText (straightWords (.binOp (tnum t o)))⟩]
      (wordAtoms (straightWords (.binOp (tnum t o)))) := by
  refine .flat (FlatLineLex.flatAt_op d hd t o) ?_ ?_
  · intro w hw
    simp only [straightWords, List.mem_singleton] at hw
    subst hw; exact controlAtom_binOp t o
  · intro w hw
    simp only [straightWords, List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw; exact head_binOp t o

/-- **The nested layout** of a tree's body at depth `d`, when its blocks nest at most
`30 - d` deep. -/
theorem nestList_bt (t : IntType) :
    ∀ (e : BTree) (d : Nat), d + e.blockDepth ≤ 30 →
      ∃ ls, NestList straightWords d (btTcode t e) ls (btToks t e)
  | .local k, d, hd => by
    have := NestList.cons (nestAt_leaf d (by simp [BTree.blockDepth] at hd; omega) k) .nil
    have e : btToks t (.local k) =
        wordAtoms (straightWords (.localGet (.id (Decompile.Convert.localName k.val)))) ++ [] := by
      rw [wordAtoms_leaf t k]; rfl
    exact ⟨_, by rw [e]; exact this⟩
  | .bin o a b, d, hd => by
    simp only [BTree.blockDepth] at hd
    obtain ⟨la, ha⟩ := nestList_bt t a d (by omega)
    obtain ⟨lb, hb⟩ := nestList_bt t b d (by omega)
    have := Decompile.Param.nestList_append (Decompile.Param.nestList_append ha hb)
      (NestList.cons (nestAt_op d (by omega) t o) .nil)
    have e : btToks t (.bin o a b) =
        btToks t a ++ btToks t b ++ (wordAtoms (straightWords (.binOp (tnum t o))) ++ []) := by
      rw [wordAtoms_op]; rfl
    exact ⟨_, by rw [e]; exact this⟩
  | .blk e, d, hd => by
    simp only [BTree.blockDepth] at hd
    obtain ⟨lb, hb⟩ := nestList_bt t e (d + 1) (by omega)
    have := NestList.cons (NestAt.block (words := straightWords) t
      (by simp [Wat.margin]; omega) hb) .nil
    simp only [List.append_nil] at this
    exact ⟨_, this⟩

theorem nestFixed_bt (t : IntType) : ∀ e : BTree, NestFixed (btTcode t e)
  | .local _ => nestFixed_of_bodyFixed (bodyFixed_localGet _)
  | .bin _ a b =>
    nestFixed_append (nestFixed_append (nestFixed_bt t a) (nestFixed_bt t b))
      (nestFixed_of_bodyFixed (bodyFixed_binOp _))
  | .blk e => nestFixed_valBlock t (nestFixed_bt t e)

theorem opKeyword_direct (t : IntType) (o : IntBinOp) :
    opKeyword t o ≠ "call_indirect" ∧ opKeyword t o ≠ "return_call_indirect" := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> decide

theorem noIndirect_bt (t : IntType) : ∀ e : BTree, NoIndirect (btToks t e)
  | .local _ => by
    intro x hx
    simp only [btToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp
  | .bin o a b => by
    intro x hx
    simp only [btToks, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact noIndirect_bt t a x hx
    · exact noIndirect_bt t b x hx
    · have := opKeyword_direct t o
      simp [this.1, this.2]
  | .blk e => by
    intro x hx
    simp only [btToks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | hx | rfl
    · simp
    · simp [-listOf_cons, listOf]
    · exact noIndirect_bt t e x hx
    · simp

/-! ## The read-back -/

/-- **Wax's native rendering of the block subprofile's lowered target reads back as `bMod`.** -/
theorem textCore_renderModule_btLowered (t : IntType) (e : BTree) (hd : e.blockDepth ≤ 29) :
    ∃ txt, Wat.renderModule .plain (btLowered t e) = .ok txt ∧
      CoreWat.textCore txt = some (bMod t e) := by
  obtain ⟨ls, hn⟩ := nestList_bt t e 1 (by omega)
  have hr := renderModule_oneFunc_nestList t (nestFixed_bt t e) hn (btTcode_ne t e)
  rw [btLowered_eq, bMod_eq]
  exact ⟨_, hr, textCore_renderModule_nest t (nestFixed_bt t e) hn (btTcode_ne t e)
    (noIndirect_bt t e) _ (fun J h => expr_bt t e J h) hr⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeWat
