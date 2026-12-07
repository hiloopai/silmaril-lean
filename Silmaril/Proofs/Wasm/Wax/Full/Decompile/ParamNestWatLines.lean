module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLines.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParse.Thms

@[expose] public section

/-! # Proofs: nested typed value blocks in Wax's native WAT printer -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines

open Silmaril Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

theorem headWords_val (t : Silmaril.Wasm.IntType) :
    Wat.blockHead "block" none (some (.valType (tval t))) =
      ["block", match t with | .i32 => "(result i32)" | .i64 => "(result i64)"] := by
  cases t <;> simp [Wat.blockHead, Wat.optId, Wat.blockType, Wat.paren, Wat.valType, tval]

theorem fill_head (col : Nat) (t : Silmaril.Wasm.IntType) (hw : col + 18 ≤ Wat.margin) :
    Wat.fill col (Wat.blockHead "block" none (some (.valType (tval t)))) =
      [blockText t] := by
  have h5 : ("block" : String).length = 5 := rfl
  rw [headWords_val]
  cases t
  · have h12 : ("(result i32)" : String).length = 12 := rfl
    simp only [Wat.fill, Wat.fill.go, h5, h12, Wat.margin] at hw ⊢
    simp (config := { decide := true }) [show col + 5 ≤ 78 by omega,
      show col + 5 + 1 + 12 ≤ 78 by omega, blockText]
  · have h12 : ("(result i64)" : String).length = 12 := rfl
    simp only [Wat.fill, Wat.fill.go, h5, h12, Wat.margin] at hw ⊢
    simp (config := { decide := true }) [show col + 5 ≤ 78 by omega,
      show col + 5 + 1 + 12 ≤ 78 by omega, blockText]

mutual

theorem instrLines_nest {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} : NestAt words d i ls ts → Wat.instrLines d i = .ok ls
  | .flat h _ _ => instrLines_flat h
  | .block t hw hb => by
    rw [Wat.instrLines, instrsLines_nest hb]
    simp only [Wat.fillLines, fill_head (2 * d) t hw, bind, Except.bind, pure, Except.pure]
    rfl

theorem instrsLines_nest {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp} :
    NestList words d is ls ts → Wat.instrsLines d is = .ok ls
  | .nil => rfl
  | .cons hi his => by
    rw [Wat.instrsLines, instrLines_nest hi, instrsLines_nest his]
    rfl

end

/-- The printed body text: the lines, each rendered and ended by a newline. -/
theorem renderInstrs_nest {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) :
    Wat.renderInstrs is d = .ok (String.join (ls.map fun l => l.render ++ "\n")) := by
  simp only [Wat.renderInstrs, instrsLines_nest h, bind, Except.bind, pure, Except.pure]

/-! ## Composition -/

theorem nestList_append {words : Target.TInstr → List String} {d : Nat}
    {a b : List Target.TInstr} {la lb : List Wat.Line} {ta tb : List SExp}
    (ha : NestList words d a la ta) (hb : NestList words d b lb tb) :
    NestList words d (a ++ b) (la ++ lb) (ta ++ tb) :=
  match ha with
  | .nil => by simpa using hb
  | .cons hi ha' => by simpa [List.append_assoc] using NestList.cons hi (nestList_append ha' hb)

theorem nestList_flat (words : Target.TInstr → List String) (d : Nat) :
    ∀ is : List Target.TInstr, (∀ i ∈ is, FlatAt d i (words i)) →
      (∀ i ∈ is, ∀ w ∈ words i, controlAtom (.atom (classify w.toList)) = false) →
      (∀ i ∈ is, ∀ w ∈ (words i).head?, w.toList.head? ≠ some '$') →
      NestList words d is (is.map fun i => ⟨d, flatText (words i)⟩) (flatAtoms words is)
  | [], _, _, _ => .nil
  | i :: is, hf, hc, hs => by
    have ih := nestList_flat words d is (fun j hj => hf j (by simp [hj]))
      (fun j hj => hc j (by simp [hj])) (fun j hj => hs j (by simp [hj]))
    have := NestList.cons (NestAt.flat (hf i (by simp)) (hc i (by simp)) (hs i (by simp))) ih
    simpa [flatAtoms, wordAtoms, List.flatMap_cons] using this

/-! ## Tokens -/

theorem balanced_append {a b : List SExp} (ha : Balanced a) (hb : Balanced b) :
    Balanced (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | tok hx _ ih => exact .tok hx ih
  | group hkw hi _ _ ih => simpa [List.append_assoc] using Balanced.group hkw hi ih

theorem balanced_wordAtoms : ∀ ws : List String,
    (∀ w ∈ ws, controlAtom (.atom (classify w.toList)) = false) → Balanced (wordAtoms ws)
  | [], _ => .nil
  | w :: ws, h => .tok (h w (by simp)) (balanced_wordAtoms ws fun v hv => h v (by simp [hv]))

theorem controlAtom_result (t : Silmaril.Wasm.IntType) :
    controlAtom (listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]) = false := by
  cases t <;> rfl

mutual

theorem balanced_nestAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} : NestAt words d i ls ts → Balanced ts
  | .flat _ hc _ => balanced_wordAtoms _ hc
  | .block t _ hb => by
    have := Balanced.group (kw := "block") (xs := []) (Or.inl rfl)
      (.tok (controlAtom_result t) (balanced_nestList hb)) .nil
    simpa using this

theorem balanced_nestList {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp} :
    NestList words d is ls ts → Balanced ts
  | .nil => .nil
  | .cons hi his => balanced_append (balanced_nestAt hi) (balanced_nestList his)

end

theorem classify_sym {cs : List Char} (h : cs.head? ≠ some '$') : ∃ s, classify cs = .sym s := by
  match cs, h with
  | [], _ => exact ⟨_, rfl⟩
  | [c], _ => exact ⟨_, rfl⟩
  | c :: d :: ds, h =>
    have hc : c ≠ '$' := fun e => h (by simp [e])
    exact ⟨String.ofList (c :: d :: ds), by simp [classify, hc]⟩

theorem nestAt_head {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} (h : NestAt words d i ls ts) :
    ∃ s tl, ts = .atom (.sym s) :: tl := by
  cases h with
  | flat hf _ hs =>
    obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil hf.ne
    obtain ⟨s, hcs⟩ := classify_sym (hs w (by simp [hw]))
    exact ⟨s, wordAtoms ws, by simp [wordAtoms, hw, hcs]⟩
  | block t _ _ => exact ⟨_, _, rfl⟩

theorem nestList_head {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) : ts = [] ∨ ∃ s tl, ts = .atom (.sym s) :: tl := by
  cases h with
  | nil => exact .inl rfl
  | @cons _ _ _ _ _ _ ts hi _ =>
    obtain ⟨s, tl, e⟩ := nestAt_head hi
    exact .inr ⟨s, tl ++ ts, by simp [e]⟩

theorem nestList_headAtom {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) : ∀ x ∈ ts.head?, ∃ a, x = .atom a := by
  rcases nestList_head h with e | ⟨s, tl, e⟩ <;> subst e <;> simp

theorem nestList_noId {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) {rest : List SExp}
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail) :
    ∀ n tail, ts ++ rest ≠ .atom (.id n) :: tail := by
  rcases nestList_head h with e | ⟨s, tl, e⟩ <;> subst e
  · simpa using hrest
  · intro n tail; simp

/-- **The reader step on a printed value block**: #9448's cursor step, with its token premises
discharged by the nested layout. -/
theorem exprFuel_nestBlock {words : Target.TInstr → List String} {d : Nat}
    {body : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words (d + 1) body ls ts) (I : IdCtx) (t : Silmaril.Wasm.IntType)
    (code : List Silmaril.Wasm.Instr) (rest : List SExp) (f : Nat)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hbody : (Source.exprFuel? f { I with labels := none :: I.labels } ts).map Subtype.val =
      some code) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "block") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (ts ++ [.atom (.sym "end")]) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun r => .block (.value (.num (.int t))) code :: r.1 :=
  exprFuel_block I t code rest f (balanced_nestList h) (nestList_headAtom h) hrest hbody

/-! ## Operator-tree bodies -/

theorem controlAtom_dollar (cs : List Char) :
    controlAtom (.atom (classify ('$' :: cs))) = false := by
  cases cs <;> simp [classify, controlAtom]

theorem idx_dollar (k : Nat) :
    ∃ cs, (Wat.idx (.id (Decompile.Convert.localName k))).toList = '$' :: cs := by
  simp only [Wat.idx, Escape.idSpelling]
  split <;> exact ⟨_, by simp; rfl⟩

theorem controlAtom_binOp (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    controlAtom (.atom (classify (Wat.binOp (tnum t o)).toList)) = false := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> decide

theorem head_binOp (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    (Wat.binOp (tnum t o)).toList.head? ≠ some '$' := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> decide

theorem mem_tcode {t : Silmaril.Wasm.IntType} {i : Target.TInstr} :
    ∀ e : OpTree, i ∈ e.tcode t →
      (∃ k : Fin 2, i = .localGet (.id (Decompile.Convert.localName k.val))) ∨
        ∃ o, i = .binOp (tnum t o)
  | .param k, h => .inl ⟨k, by simpa [OpTree.tcode] using h⟩
  | .bin o a b, h => by
    simp only [OpTree.tcode, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact mem_tcode a h
    · exact mem_tcode b h
    · exact .inr ⟨o, h⟩

theorem nestList_optree (d : Nat) (hd : d ≤ 23) (t : Silmaril.Wasm.IntType) (e : OpTree) :
    NestList straightWords d (e.tcode t) ((e.tcode t).map fun i => ⟨d, flatText (straightWords i)⟩)
      (flatAtoms straightWords (e.tcode t)) := by
  refine nestList_flat straightWords d _ (flatAt_optree d hd t e) ?_ ?_
  · intro i hi w hw
    rcases mem_tcode e hi with ⟨k, rfl⟩ | ⟨o, rfl⟩
    · simp only [straightWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · decide
      · obtain ⟨cs, hcs⟩ := idx_dollar k.val
        rw [hcs]; exact controlAtom_dollar cs
    · simp only [straightWords, List.mem_singleton] at hw
      subst hw; exact controlAtom_binOp t o
  · intro i hi w hw
    rcases mem_tcode e hi with ⟨k, rfl⟩ | ⟨o, rfl⟩
    · simp only [straightWords, List.head?_cons, Option.mem_def, Option.some.injEq] at hw
      subst hw; decide
    · simp only [straightWords, List.head?_cons, Option.mem_def, Option.some.injEq] at hw
      subst hw; exact head_binOp t o

theorem nestAt_binOp (d : Nat) (hd : d ≤ 23) (t : Silmaril.Wasm.IntType)
    (o : Silmaril.Wasm.IntBinOp) :
    NestAt straightWords d (.binOp (tnum t o))
      [⟨d, flatText (straightWords (.binOp (tnum t o)))⟩]
      (wordAtoms (straightWords (.binOp (tnum t o)))) := by
  have hf := flatAt_optree d hd t (.bin o (.param 0) (.param 0)) (.binOp (tnum t o))
    (by simp [OpTree.tcode])
  refine .flat hf ?_ ?_
  · intro w hw
    simp only [straightWords, List.mem_singleton] at hw
    subst hw; exact controlAtom_binOp t o
  · intro w hw
    simp only [straightWords, List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw; exact head_binOp t o

/-! ## The representative -/

theorem nestList_rep :
    NestList straightWords 1 nestRepBody
      (((OpTree.param 0).tcode .i32).map (fun i => ⟨1, flatText (straightWords i)⟩) ++
        (⟨1, blockText .i32⟩ :: (nestRepInner.tcode .i32).map
            (fun i => ⟨2, flatText (straightWords i)⟩) ++ [⟨1, "end"⟩]) ++
        [⟨1, flatText (straightWords (.binOp (tnum .i32 .add)))⟩])
      (flatAtoms straightWords ((OpTree.param 0).tcode .i32) ++
        (.atom (.sym "block") :: listOf [.atom (.sym "result"), .atom (.sym "i32")] ::
          (flatAtoms straightWords (nestRepInner.tcode .i32) ++ [.atom (.sym "end")])) ++
        wordAtoms (straightWords (.binOp (tnum .i32 .add)))) := by
  have h0 := nestList_optree 1 (by omega) .i32 (.param 0)
  have hb := NestAt.block (words := straightWords) (d := 1) .i32 (by decide)
    (nestList_optree 2 (by omega) .i32 nestRepInner)
  have ha := nestAt_binOp 1 (by omega) .i32 .add
  have := nestList_append h0 (.cons hb (.cons ha .nil))
  simpa [nestRepBody, typeWord] using this

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines
