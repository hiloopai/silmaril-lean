module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWat.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockWatParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteWatParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeWat
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteTopWat
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteWatLines

@[expose] public section

/-! # Proofs: structured `i32` bodies, printed by Wax and read back -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockWatParse

/-! ## The scan over `SBalanced` runs -/

theorem split_if_open (s : Bool) (d : Nat) (ys : List SExp) :
    Source.splitControl s d (.atom (.sym "if") :: ys) =
      (.atom (.sym "if") :: (Source.splitControl s (d + 1) ys).1,
        (Source.splitControl s (d + 1) ys).2) := by
  rw [Source.splitControl]; simp

theorem split_else_inner (s : Bool) (d : Nat) (ys : List SExp) :
    Source.splitControl s (d + 1) (.atom (.sym "else") :: ys) =
      (.atom (.sym "else") :: (Source.splitControl s (d + 1) ys).1,
        (Source.splitControl s (d + 1) ys).2) := by
  rw [Source.splitControl]; simp

/-- **An `SBalanced` run is passed over whole**, at any depth. -/
theorem ssplit_balanced (s : Bool) {body : List SExp} (hb : SBalanced body) :
    ∀ (d : Nat) (zs : List SExp), Source.splitControl s d (body ++ zs) =
      (body ++ (Source.splitControl s d zs).1, (Source.splitControl s d zs).2) := by
  induction hb with
  | nil => intro d zs; simp
  | tok hx _ ih =>
    intro d zs
    rw [List.cons_append, split_plain s d hx, ih]
    simp
  | group hkw _ _ ihi ih =>
    intro d zs
    simp only [List.cons_append, List.append_assoc]
    rw [split_open s d hkw, ihi, split_close, ih]
  | ifg _ _ _ iht ihe ih =>
    intro d zs
    simp only [List.cons_append, List.append_assoc]
    rw [split_if_open, iht, split_else_inner, ihe, split_close, ih]

theorem ssplit_body_end (s : Bool) {body : List SExp} (hb : SBalanced body) (rest : List SExp) :
    Source.splitControl s 0 (body ++ .atom (.sym "end") :: rest) =
      (body, .atom (.sym "end") :: rest) := by
  rw [ssplit_balanced s hb]
  rw [Source.splitControl]
  simp

theorem ssplit_then_else {a : List SExp} (ha : SBalanced a) (zs : List SExp) :
    Source.splitControl true 0 (a ++ .atom (.sym "else") :: zs) =
      (a, .atom (.sym "else") :: zs) := by
  rw [ssplit_balanced true ha 0, IteWatParse.split_else]; simp

theorem sbalanced_append {a b : List SExp} (ha : SBalanced a) (hb : SBalanced b) :
    SBalanced (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | tok hx _ ih => exact .tok hx ih
  | group hkw hi _ _ ih => simpa [List.append_assoc] using SBalanced.group hkw hi ih
  | ifg ht he _ _ _ ih => simpa [List.append_assoc] using SBalanced.ifg ht he ih

/-! ## Control steps over a scan fact -/

theorem control_block_of (I : IdCtx) (t : IntType) {body : List SExp} (code : List Instr)
    (rest : List SExp) (f : Nat)
    (hsplit : Source.splitControl false 0 (body ++ .atom (.sym "end") :: rest) =
      (body, .atom (.sym "end") :: rest))
    (hb0 : ∀ x ∈ body.head?, ∃ a, x = .atom a)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hbody : (Source.exprFuel? f { I with labels := none :: I.labels } body).map Subtype.val =
      some code) :
    ((Source.controlFuel? (f + 1) I
      (.atom (.sym "block") :: resultTree t :: (body ++ .atom (.sym "end") :: rest))).map
      fun p => (p.instruction, p.rest)) = some (.block (.value (.num (.int t))) code, rest) := by
  have hhd : ∀ x ∈ (body ++ .atom (.sym "end") :: rest).head?, ∃ a, x = .atom a := by
    cases body with
    | nil => simp
    | cons y ys => simpa using hb0 y (by simp)
  have hh := header_block t _ hhd
  obtain ⟨⟨_, psig⟩, hsig, hsv⟩ := Option.map_eq_some_iff.mp
    (blockSignature_value I t (body ++ .atom (.sym "end") :: rest))
  change _ = BlockType.value (ValType.num (.int t)) at hsv
  subst hsv
  obtain ⟨⟨_, pb⟩, hbd, hbv⟩ := Option.map_eq_some_iff.mp hbody
  change _ = code at hbv
  subst hbv
  obtain ⟨⟨etoks, erest, esound⟩, hen, hev⟩ := Option.map_eq_some_iff.mp (endName_none rest hrest)
  simp only [Prod.mk.injEq] at hev
  obtain ⟨rfl, rfl⟩ := hev
  simp only [Source.controlFuel?, hh, Option.bind_eq_bind, Option.bind_some, hsig]
  simp [Source.label?, blockHeader, Source.mapCertified, hsplit, hen, Source.idSyntax,
    Source.Header.typeSyntax]
  rw [show (Source.splitControl false 0
      (List.drop 0 (body ++ .atom (.sym "end") :: erest))).1 = body by simp [hsplit], hbd]
  rfl

theorem exprFuel_block_of (I : IdCtx) (t : IntType) {body : List SExp} (code : List Instr)
    (rest : List SExp) (f : Nat)
    (hsplit : Source.splitControl false 0 (body ++ .atom (.sym "end") :: rest) =
      (body, .atom (.sym "end") :: rest))
    (hb0 : ∀ x ∈ body.head?, ∃ a, x = .atom a)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hbody : (Source.exprFuel? f { I with labels := none :: I.labels } body).map Subtype.val =
      some code) :
    (Source.exprFuel? (f + 2) I (blockToks t body ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun d => .block (.value (.num (.int t))) code :: d.1 := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp
    (control_block_of I t code rest f hsplit hb0 hrest hbody)
  rcases p with ⟨c, r, i, hs, hso⟩
  simp only [Prod.mk.injEq] at hpv
  obtain ⟨rfl, rfl⟩ := hpv
  have hxs : blockToks t body ++ r =
      .atom (.sym "block") :: (resultTree t :: (body ++ .atom (.sym "end") :: r)) := by
    simp [blockToks]
  rw [hxs, Source.exprFuel?]
  simp only [hp, Option.bind_eq_bind, Option.bind_some, ite_true]
  cases Source.exprFuel? (f + 1) I r <;> rfl

theorem control_ifElse_of (I : IdCtx) (t : IntType) {a b : List SExp} (ca cb : List Instr)
    (rest : List SExp) (f : Nat)
    (hsplitA : Source.splitControl true 0
        (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)) =
      (a, .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)))
    (hsplitB : Source.splitControl false 0 (b ++ .atom (.sym "end") :: rest) =
      (b, .atom (.sym "end") :: rest))
    (ha0 : ∀ x ∈ a.head?, ∃ y, x = .atom y) (hb0 : ∀ n, b.head? ≠ some (.atom (.id n)))
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } a).map Subtype.val =
      some ca)
    (hcb : (Source.exprFuel? f { I with labels := none :: I.labels } b).map Subtype.val =
      some cb) :
    ((Source.controlFuel? (f + 1) I
      (.atom (.sym "if") :: resultTree t ::
        (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)))).map
      fun p => (p.instruction, p.rest)) = some (.if_ (.value (.num (.int t))) ca cb, rest) := by
  have hhd : ∀ x ∈ (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)).head?,
      ∃ y, x = .atom y := by
    cases a with
    | nil => simp
    | cons y ys => simpa using ha0 y (by simp)
  have hh := IteWatParse.header_if t _ hhd
  obtain ⟨⟨_, psig⟩, hsig, hsv⟩ := Option.map_eq_some_iff.mp
    (blockSignature_value I t (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)))
  change _ = BlockType.value (ValType.num (.int t)) at hsv
  subst hsv
  obtain ⟨⟨_, pa⟩, had, hav⟩ := Option.map_eq_some_iff.mp hca
  change _ = ca at hav
  subst hav
  obtain ⟨⟨_, pb⟩, hbd, hbv⟩ := Option.map_eq_some_iff.mp hcb
  change _ = cb at hbv
  subst hbv
  have hbrest : ∀ n tail, b ++ .atom (.sym "end") :: rest ≠ .atom (.id n) :: tail := by
    intro n tail h
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact hb0 n (by simp [h.1])
  obtain ⟨⟨ltoks, lrest, lsound⟩, hel, hlv⟩ :=
    Option.map_eq_some_iff.mp (endName_none _ hbrest)
  simp only [Prod.mk.injEq] at hlv
  obtain ⟨rfl, rfl⟩ := hlv
  obtain ⟨⟨etoks, erest, esound⟩, hen, hev⟩ := Option.map_eq_some_iff.mp (endName_none rest hrest)
  simp only [Prod.mk.injEq] at hev
  obtain ⟨rfl, rfl⟩ := hev
  simp only [Source.controlFuel?, hh, Option.bind_eq_bind, Option.bind_some, hsig]
  simp [Source.label?, blockHeader, Source.mapCertified, hsplitA, hel, hsplitB, hen,
    Source.idSyntax, Source.Header.typeSyntax]
  rw [show (Source.splitControl true 0 (List.drop 0
      (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: erest)))).1 = a by
        simp [hsplitA], had,
    show (Source.splitControl false 0 (b ++ .atom (.sym "end") :: erest)).1 = b by
      simp [hsplitB], hbd]
  rfl

/-! ## The cursor steps -/


theorem exprFuel_ifElse_of (I : IdCtx) (t : IntType) {a b : List SExp} (ca cb : List Instr)
    (rest : List SExp) (f : Nat)
    (hsplitA : Source.splitControl true 0
        (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)) =
      (a, .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)))
    (hsplitB : Source.splitControl false 0 (b ++ .atom (.sym "end") :: rest) =
      (b, .atom (.sym "end") :: rest))
    (ha0 : ∀ x ∈ a.head?, ∃ y, x = .atom y) (hb0 : ∀ n, b.head? ≠ some (.atom (.id n)))
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } a).map Subtype.val =
      some ca)
    (hcb : (Source.exprFuel? f { I with labels := none :: I.labels } b).map Subtype.val =
      some cb) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "if") :: resultTree t ::
        (a ++ .atom (.sym "else") :: (b ++ [.atom (.sym "end")])) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun d => .if_ (.value (.num (.int t))) ca cb :: d.1 := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp
    (control_ifElse_of I t ca cb rest f hsplitA hsplitB ha0 hb0 hrest hca hcb)
  rcases p with ⟨c, r, i, hs, hso⟩
  simp only [Prod.mk.injEq] at hpv
  obtain ⟨rfl, rfl⟩ := hpv
  have hxs : (.atom (.sym "if") :: resultTree t ::
      (a ++ .atom (.sym "else") :: (b ++ [.atom (.sym "end")])) ++ r : List SExp) =
      .atom (.sym "if") ::
        (resultTree t :: (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: r))) := by
    simp
  rw [hxs, Source.exprFuel?]
  simp only [hp, Option.bind_eq_bind, Option.bind_some, ite_true]
  cases Source.exprFuel? (f + 1) I r <;> rfl


/-! ## Tokens of a tree -/

theorem stToks_head : ∀ e : STree, ∃ s tl, stToks e = .atom (.sym s) :: tl
  | .local _ => ⟨_, _, rfl⟩
  | .bin o a b => by
    obtain ⟨s, tl, h⟩ := stToks_head a
    exact ⟨s, tl ++ (stToks b ++ [.atom (.sym (opKeyword .i32 o))]), by simp [stToks, h]⟩
  | .blk _ => ⟨_, _, rfl⟩
  | .ite c a b => by
    obtain ⟨s, tl, h⟩ := stToks_head c
    exact ⟨s, tl ++ (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym "i32")] ::
      (stToks a ++ .atom (.sym "else") :: (stToks b ++ [.atom (.sym "end")]))),
      by simp [stToks, h]⟩

theorem stToks_headAtom (e : STree) : ∀ x ∈ (stToks e).head?, ∃ y, x = .atom y := by
  obtain ⟨s, tl, h⟩ := stToks_head e
  simp [h]

theorem stToks_noId (e : STree) : ∀ n, (stToks e).head? ≠ some (.atom (.id n)) := by
  obtain ⟨s, tl, h⟩ := stToks_head e
  simp [h]

theorem controlAtom_res :
    controlAtom (listOf [.atom (.sym "result"), .atom (.sym "i32")]) = false := rfl

theorem sbalanced_st : ∀ e : STree, SBalanced (stToks e)
  | .local _ => .tok (by decide) (.tok (by simp [controlAtom]) .nil)
  | .bin o a b =>
    sbalanced_append (sbalanced_append (sbalanced_st a) (sbalanced_st b))
      (.tok (BTreeWat.controlAtom_opKeyword .i32 o) .nil)
  | .blk e => by
    simpa [stToks] using SBalanced.group (kw := "block") (xs := []) (Or.inl rfl)
      (.tok controlAtom_res (sbalanced_st e)) .nil
  | .ite c a b => by
    have := sbalanced_append (sbalanced_st c)
      (SBalanced.ifg (xs := []) (.tok controlAtom_res (sbalanced_st a)) (sbalanced_st b) .nil)
    simpa [stToks] using this

theorem st_code_length : ∀ e : STree, (stCode e).length + 1 ≤ (stToks e).length
  | .local _ => by simp [stCode, stToks]
  | .bin _ a b => by
    have ha := st_code_length a
    have hb := st_code_length b
    simp only [stCode, stToks, List.length_append, List.length_singleton]
    omega
  | .blk _ => by simp [stCode, stToks]
  | .ite c a b => by
    have hc := st_code_length c
    simp only [stCode, stToks, List.length_append, List.length_cons]
    omega

/-! ## The cursor -/

theorem leaf_step (f : Nat) (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (k : Fin 2)
    (rest : List SExp) :
    (Source.exprFuel? (f + 1) I (stToks (.local k) ++ rest)).map Subtype.val =
      (Source.exprFuel? f I rest).map fun d => stCode (.local k) ++ d.1 :=
  BTreeWat.leaf_step f I h .i32 k rest

/-- **The cursor**: a tree's tokens read as its code, then the rest, in every context naming the
parameters, given fuel at least the token count and a rest that does not start with `$id`. -/
theorem stcursor :
    ∀ (e : STree) (I : IdCtx), I.locals = [some "x_0", some "x_1"] →
      ∀ (f : Nat) (rest : List SExp), (∀ n tail, rest ≠ .atom (.id n) :: tail) →
        (stToks e).length ≤ f →
        (Source.exprFuel? f I (stToks e ++ rest)).map Subtype.val =
          (Source.exprFuel? (f - (stCode e).length) I rest).map fun d => stCode e ++ d.1
  | .local k, I, h, f, rest, _, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [stToks] at hf; omega⟩
    rw [leaf_step f' I h k rest]
    simp [stCode]
  | .bin o a b, I, h, f, rest, hrest, hf => by
    have hla := st_code_length a
    have hlb := st_code_length b
    simp only [stToks, List.length_append, List.length_singleton] at hf
    have e1 : stToks (.bin o a b) ++ rest =
        stToks a ++ (stToks b ++ (.atom (.sym (opKeyword .i32 o)) :: rest)) := by
      simp [stToks]
    have hrb : ∀ n tail, stToks b ++ (.atom (.sym (opKeyword .i32 o)) :: rest) ≠
        .atom (.id n) :: tail := by
      obtain ⟨s, tl, hb⟩ := stToks_head b
      intro n tail; simp [hb]
    have hro : ∀ n tail, (.atom (.sym (opKeyword .i32 o)) :: rest : List SExp) ≠
        .atom (.id n) :: tail := by
      intro n tail; simp
    rw [e1, stcursor a I h f _ hrb (by omega), OpTreeWaxFunc.pmap_prefix,
      stcursor b I h (f - (stCode a).length) _ hro (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - (stCode a).length - (stCode b).length = g + 1 :=
      ⟨f - (stCode a).length - (stCode b).length - 1, by omega⟩
    rw [hg, OpTreeWaxFunc.pmap_prefix (pre := stCode b), BTreeWat.op_step g I .i32 o rest]
    have e2 : f - (stCode (.bin o a b)).length = g := by
      simp only [stCode, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [stCode]
  | .blk e, I, h, f, rest, hrest, hf => by
    have hle := st_code_length e
    simp only [stToks, List.length_cons, List.length_append] at hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    have hI : ({ I with labels := none :: I.labels } : IdCtx).locals =
        [some "x_0", some "x_1"] := h
    have hb := stcursor e { I with labels := none :: I.labels } hI g [] (by simp) (by omega)
    rw [List.append_nil] at hb
    obtain ⟨g', hg'⟩ : ∃ g', g - (stCode e).length = g' + 1 :=
      ⟨g - (stCode e).length - 1, by omega⟩
    rw [hg', BTreeWat.exprFuel_nil] at hb
    have := exprFuel_block_of I .i32 (stCode e) rest g
      (ssplit_body_end false (sbalanced_st e) rest) (stToks_headAtom e) hrest (by simpa using hb)
    rw [show stToks (.blk e) ++ rest = blockToks .i32 (stToks e) ++ rest by
      simp [stToks, blockToks, resultTree, typeWord], this]
    simp [stCode]
  | .ite c a b, I, h, f, rest, hrest, hf => by
    have hlc := st_code_length c
    have hla := st_code_length a
    have hlb := st_code_length b
    simp only [stToks, List.length_append, List.length_cons] at hf
    have hI : ({ I with labels := none :: I.labels } : IdCtx).locals =
        [some "x_0", some "x_1"] := h
    have hif : ∀ n tail, (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym "i32")] ::
        (stToks a ++ .atom (.sym "else") :: (stToks b ++ [.atom (.sym "end")])) ++ rest :
          List SExp) ≠ .atom (.id n) :: tail := by
      intro n tail; simp
    have e1 : stToks (.ite c a b) ++ rest = stToks c ++
        ((.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym "i32")] ::
          (stToks a ++ .atom (.sym "else") :: (stToks b ++ [.atom (.sym "end")]))) ++ rest) := by
      simp [stToks]
    rw [e1, stcursor c I h f _ hif (by omega), OpTreeWaxFunc.pmap_prefix]
    obtain ⟨g, hg⟩ : ∃ g, f - (stCode c).length = g + 2 :=
      ⟨f - (stCode c).length - 2, by omega⟩
    have hra := stcursor a { I with labels := none :: I.labels } hI g [] (by simp) (by omega)
    have hrb := stcursor b { I with labels := none :: I.labels } hI g [] (by simp) (by omega)
    rw [List.append_nil] at hra hrb
    obtain ⟨ga, hga⟩ : ∃ ga, g - (stCode a).length = ga + 1 :=
      ⟨g - (stCode a).length - 1, by omega⟩
    obtain ⟨gb, hgb⟩ : ∃ gb, g - (stCode b).length = gb + 1 :=
      ⟨g - (stCode b).length - 1, by omega⟩
    rw [hga, BTreeWat.exprFuel_nil] at hra
    rw [hgb, BTreeWat.exprFuel_nil] at hrb
    have h2 := exprFuel_ifElse_of I .i32 (stCode a) (stCode b) rest g
      (ssplit_then_else (sbalanced_st a) _) (ssplit_body_end false (sbalanced_st b) rest)
      (stToks_headAtom a) (stToks_noId b) hrest (by simpa using hra) (by simpa using hrb)
    rw [hg, show (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym "i32")] ::
        (stToks a ++ .atom (.sym "else") :: (stToks b ++ [.atom (.sym "end")])) ++ rest :
          List SExp) = .atom (.sym "if") :: resultTree .i32 ::
        (stToks a ++ .atom (.sym "else") :: (stToks b ++ [.atom (.sym "end")])) ++ rest by
      simp [resultTree, typeWord], h2]
    have e2 : f - (stCode (.ite c a b)).length = g + 1 := by
      simp only [stCode, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? (g + 1) I rest <;> simp [stCode]

/-- **The body read**: `Source.expr?` reads a tree's tokens as its code, at its own budget. -/
theorem expr_st (e : STree) (J : IdCtx) (h : J.locals = [some "x_0", some "x_1"]) :
    (Source.expr? J (stToks e)).map Subtype.val = some (stCode e) := by
  unfold Source.expr?
  have hF := OpTreeSourceParse.foldl_ge (stToks e) 1
  have hl := st_code_length e
  have := stcursor e J h ((stToks e).foldl (fun n x => n + syntaxNodes x + 1) 1) []
    (by simp) (by omega)
  rw [List.append_nil] at this
  rw [this]
  obtain ⟨g, hg⟩ : ∃ g, (stToks e).foldl (fun n x => n + syntaxNodes x + 1) 1 -
      (stCode e).length = g + 1 :=
    ⟨(stToks e).foldl (fun n x => n + syntaxNodes x + 1) 1 - (stCode e).length - 1, by omega⟩
  rw [hg, BTreeWat.exprFuel_nil]
  simp

/-! ## The printer's lines -/

theorem stTcode_ne : ∀ e : STree, stTcode e ≠ []
  | .local _ => by simp [stTcode]
  | .bin _ _ _ => by simp [stTcode]
  | .blk _ => by simp [stTcode]
  | .ite _ _ _ => by simp [stTcode]

theorem instrsLines_single {d : Nat} {i : Target.TInstr} {l : List Wat.Line}
    (h : Wat.instrLines d i = .ok l) : Wat.instrsLines d [i] = .ok l := by
  simp [Wat.instrsLines, h, bind, Except.bind, pure, Except.pure]

/-- **The lines**: production `Wat.instrsLines` prints a tree as `stLines`, under the width
bound. -/
theorem instrsLines_st : ∀ (e : STree) (d : Nat), d + stNest e ≤ 30 →
    Wat.instrsLines d (stTcode e) = .ok (stLines d e)
  | .local k, d, hd => by
    simp only [stNest] at hd
    exact instrsLines_single (NestWatLines.instrLines_nest (BTreeWat.nestAt_leaf d (by omega) k))
  | .bin o a b, d, hd => by
    simp only [stNest] at hd
    have hop := instrsLines_single
      (NestWatLines.instrLines_nest (BTreeWat.nestAt_op d (by omega) .i32 o))
    exact IteTopWat.instrsLines_append d _ _ _ _ (IteTopWat.instrsLines_append d _ _ _ _
      (instrsLines_st a d (by omega)) (instrsLines_st b d (by omega))) hop
  | .blk e, d, hd => by
    simp only [stNest] at hd
    refine instrsLines_single ?_
    show Wat.instrLines d (valBlock .i32 (stTcode e)) = _
    rw [valBlock, Wat.instrLines, instrsLines_st e (d + 1) (by omega)]
    simp only [Wat.fillLines, NestWatLines.fill_head (2 * d) .i32 (by simp [Wat.margin]; omega),
      bind, Except.bind, pure, Except.pure]
    rfl
  | .ite c a b, d, hd => by
    simp only [stNest] at hd
    have hif : Wat.instrLines d (valIf .i32 (stTcode a) (stTcode b)) =
        .ok (⟨d, ifText .i32⟩ ::
          (stLines (d + 1) a ++ (⟨d, "else"⟩ :: stLines (d + 1) b) ++ [⟨d, "end"⟩])) := by
      have hne : ¬ (stTcode b).isEmpty = true := by simpa using stTcode_ne b
      rw [valIf, Wat.instrLines, instrsLines_st a (d + 1) (by omega),
        instrsLines_st b (d + 1) (by omega)]
      simp only [Wat.fillLines, IteWatLines.fill_ifHead (2 * d) .i32 (by simp [Wat.margin]; omega),
        bind, Except.bind, pure, Except.pure, hne]
      rfl
    exact IteTopWat.instrsLines_append d _ _ _ _ (instrsLines_st c d (by omega))
      (instrsLines_single hif)

/-! ## Lexing pieces and proper tokens -/

theorem linesPieces_st : ∀ (e : STree) (d : Nat), NestWatLex.LinesPieces (stLines d e) (stToks e)
  | .local k, d => by
    have hf := FlatLineLex.flatAt_leaf 0 (by omega) k
    have := NestWatLex.linesPieces_flat d _ hf.ne hf.words
    rwa [BTreeWat.wordAtoms_leaf .i32 k] at this
  | .bin o a b, d => by
    have hf := FlatLineLex.flatAt_op 0 (by omega) .i32 o
    have hop := NestWatLex.linesPieces_flat d _ hf.ne hf.words
    rw [BTreeWat.wordAtoms_op .i32 o] at hop
    exact NestWatLex.linesPieces_append (NestWatLex.linesPieces_append (linesPieces_st a d)
      (linesPieces_st b d)) hop
  | .blk e, d => by
    have := NestWatLex.linesPieces_append (NestWatLex.linesPieces_head d .i32)
      (NestWatLex.linesPieces_append (linesPieces_st e (d + 1)) (NestWatLex.linesPieces_end d))
    simpa [stLines, stToks, typeWord] using this
  | .ite c a b, d => by
    have := NestWatLex.linesPieces_append (linesPieces_st c d)
      (NestWatLex.linesPieces_append (IteWatLines.linesPieces_ifHead d .i32)
        (NestWatLex.linesPieces_append (linesPieces_st a (d + 1))
          (NestWatLex.linesPieces_append (IteWatLines.linesPieces_else d)
            (NestWatLex.linesPieces_append (linesPieces_st b (d + 1))
              (NestWatLex.linesPieces_end d)))))
    simpa [stLines, stToks, typeWord] using this

theorem proper_res : OpTreeWaxLex.Proper (listOf [.atom (.sym "result"), .atom (.sym "i32")]) := by
  refine .list ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl) <;> exact .atom _

theorem proper_st : ∀ (e : STree), ∀ x ∈ stToks e, OpTreeWaxLex.Proper x
  | .local _, x, hx => by
    simp only [stToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact .atom _
  | .bin _ a b, x, hx => by
    simp only [stToks, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact proper_st a x hx
    · exact proper_st b x hx
    · exact .atom _
  | .blk e, x, hx => by
    simp only [stToks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | hx | rfl
    · exact .atom _
    · exact proper_res
    · exact proper_st e x hx
    · exact .atom _
  | .ite c a b, x, hx => by
    simp only [stToks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl | hx | rfl | hx | rfl
    · exact proper_st c x hx
    · exact .atom _
    · exact proper_res
    · exact proper_st a x hx
    · exact .atom _
    · exact proper_st b x hx
    · exact .atom _

/-! ## Pre-layout and hints -/

theorem nestFixed_st : ∀ e : STree, NestFixed (stTcode e)
  | .local _ => NestPreLayout.nestFixed_of_bodyFixed (PreLayout.bodyFixed_localGet _)
  | .bin _ a b =>
    NestPreLayout.nestFixed_append (NestPreLayout.nestFixed_append (nestFixed_st a)
      (nestFixed_st b)) (NestPreLayout.nestFixed_of_bodyFixed (PreLayout.bodyFixed_binOp _))
  | .blk e => NestPreLayout.nestFixed_valBlock .i32 (nestFixed_st e)
  | .ite c a b => NestPreLayout.nestFixed_append (nestFixed_st c)
      (IteTopWat.nestFixed_valIf .i32 (nestFixed_st a) (nestFixed_st b))

open IteTopWat (HintFreeI hintFreeI_append ctl_tail quiet_kw) in
theorem hintFreeI_st : ∀ e : STree, HintFreeI (stToks e)
  | .local _ => .tok (quiet_kw _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)) (.tok (.inr ⟨_, rfl⟩) .nil)
  | .bin o a b =>
    hintFreeI_append (hintFreeI_append (hintFreeI_st a) (hintFreeI_st b))
      (.tok (OpTreeWaxContext.opKeyword_quiet .i32 o) .nil)
  | .blk e => by
    obtain ⟨s, tl, he⟩ := stToks_head e
    exact ctl_tail (Or.inl rfl) .i32
      (hintFreeI_append (hintFreeI_st e) (.tok (quiet_kw _ (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)) .nil))
      ⟨s, tl ++ [.atom (.sym "end")], by simp [he]⟩
  | .ite c a b => by
    obtain ⟨s, tl, ha⟩ := stToks_head a
    have hend : HintFreeI [.atom (.sym "end")] := .tok (quiet_kw _ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)) .nil
    have helse : OpTreeWaxContext.Quiet (.atom (.sym "else")) := quiet_kw _ (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hintFreeI_append (hintFreeI_st c) (ctl_tail (Or.inr rfl) .i32
      (hintFreeI_append (hintFreeI_st a) (.tok helse (hintFreeI_append (hintFreeI_st b) hend)))
      ⟨s, tl ++ .atom (.sym "else") :: (stToks b ++ [.atom (.sym "end")]), by simp [ha]⟩)

theorem syntaxTypeHints_st (e : STree) (R : IdCtx) : Source.syntaxTypeHints R (stToks e) = [] :=
  IteTopWat.hints_hintFreeI R _ _ (hintFreeI_st e)

/-! ## The read-back -/

theorem textCore_renderModule_st (e : STree) (hw : stNest e ≤ 29) :
    ∃ txt, Wat.renderModule .plain (oneFuncLowered .i32 (stTcode e)) = .ok txt ∧
      CoreWat.textCore txt = some (treeMod .i32 (stCode e)) := by
  have hl := instrsLines_st e 1 (by omega)
  rw [NestPreLayout.renderModule_oneFunc_nest .i32 (nestFixed_st e) (stTcode_ne e)]
  have hr : Wat.renderInstrs (stTcode e) 1 =
      .ok (String.join ((stLines 1 e).map fun l => l.render ++ "\n")) := by
    simp only [Wat.renderInstrs, hl, bind, Except.bind, pure, Except.pure]
  rw [hr]
  refine ⟨_, rfl, ?_⟩
  have hx := sexpWatFullExec?_of_bytes
    (sexpWatByteExec?_of_original (IteTopWat.sexpWatExec_oneFuncText_pieces .i32
      (linesPieces_st e 1) (proper_st e)))
  rw [CoreWat.textCore, hx, Option.bind_some]
  obtain ⟨s, tl, hh⟩ := stToks_head e
  exact parseSupported_oneFuncWaxTree_of_hints .i32 _ _ ⟨_, _, hh⟩ (syntaxTypeHints_st e)
    (fun J h => expr_st e J h)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWat
