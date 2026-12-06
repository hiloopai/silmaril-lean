module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeSourceParse
import all Init.Data.String.Defs

@[expose] public section

/-! # Proofs: the source-WAT function field of Wax's rendering

* `waxBody_eq_srcToks`: the body atoms the lexer reads from Wax's rendering (`waxBody`) are
  exactly the identifier-form tokens the expression cursor reads (`OpTree.srcToks`). For each
  operator, Wax's printed mnemonic is the canonical keyword; that is a finite check.
* `header_func`: `Source.header? "func"` splits the function field into `funcHeader`. Every body
  starts with the atom `local.get` (`srcToks_head`), so the header lists stop before it.
* `exports_run`, `params_val`, `results_val`, `index_t0`, `typeUse_func`: the export name, the
  two named parameters, the result and the type use `(type $t_0)`, in any context whose first
  type name is `t_0` and whose type `0` is `[T T] → [T]`.
* `func_wax`: `Source.WithUses.func?` on the whole field, using the expression cursor
  `expr_srcToks` in the context extended by the parameters.
* `pcursor`, `pexpr_srcToks`: the same cursor for the plain `Source.exprFuel?`/`Source.expr?`
  (no uses), from the shared one-instruction facts `plain_leaf` and `plain_op`.
* `func_plain`: the plain `Source.func?` on the whole field.
* `inlineImport_none`, `field_func`: the production `Source.field?` first tries
  `inlineImportField?`, which fails because the body starts with `local.get`. It then dispatches
  the `func` field to the plain `func?` (before `WithUses.func?`), which succeeds.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc

open Silmaril Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding

theorem mnemonic_eq (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    Wat.binOp (tnum t o) = opKeyword t o := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl

theorem waxBody_eq_srcToks (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, waxBody t e = e.srcToks t
  | .param k => rfl
  | .bin o a b => by
    have ha := waxBody_eq_srcToks t a
    have hb := waxBody_eq_srcToks t b
    simp only [waxBody, OpTree.tcode, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at ha hb ⊢
    rw [ha, hb]
    simp [OpTree.srcToks, instrAtoms, mnemonic_eq]

theorem srcToks_head (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, ∃ rest, e.srcToks t = .atom (.sym "local.get") :: rest
  | .param k => ⟨_, rfl⟩
  | .bin o a b => by
    obtain ⟨r, hr⟩ := srcToks_head t a
    exact ⟨r ++ b.srcToks t ++ [.atom (.sym (opKeyword t o))], by simp [OpTree.srcToks, hr]⟩

open Silmaril.Wasm.Text.Core in
theorem header_func (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Source.header? "func" (listOf (waxFuncHead t ++ e.srcToks t)) =
      some (funcHeader t (e.srcToks t)) := by
  obtain ⟨r, hr⟩ := srcToks_head t e
  rw [hr, Source.header?, toList?_listOf]
  cases t <;> rfl

theorem exports_lit :
    (Source.exports? [listOf [.atom (.sym "export"), .atom (.str [114, 117, 110])]]).map
      Subtype.val = some ["run"] := by
  decide

theorem exports_run (t : Silmaril.Wasm.IntType) (body : List SExp) :
    (Source.exports? (funcHeader t body).exports).map Subtype.val = some ["run"] :=
  exports_lit

open Silmaril.Wasm.Text.Core in
theorem params_val (I : IdCtx) (t : Silmaril.Wasm.IntType) (body : List SExp) :
    (Source.concat? (Source.param? I) (funcHeader t body).params).map Subtype.val =
      some [(.num (.int t), some "x_0"), (.num (.int t), some "x_1")] := by
  cases t <;> rfl

open Silmaril.Wasm.Text.Core in
theorem results_val (I : IdCtx) (t : Silmaril.Wasm.IntType) (body : List SExp) :
    (Source.concat? (Source.result? I) (funcHeader t body).results).map Subtype.val =
      some [.num (.int t)] := by
  cases t <;> rfl

theorem index_t0 {k : Silmaril.Wasm.IndexKind} (ts : List (Option String)) :
    (Source.index? (k := k) (some "t_0" :: ts) (.atom (.id "t_0"))).map Subtype.val =
      some ⟨0⟩ := by
  rfl

open Silmaril.Wasm.Text.Core in
theorem typeUse_func (I : IdCtx) (ts : List (Option String)) (t : Silmaril.Wasm.IntType)
    (body : List SExp) (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩) :
    (Source.typeUse? I (funcHeader t body)).map (fun tu => (tu.index, tu.parameters, tu.uses)) =
      some (⟨0⟩, [some "x_0", some "x_1"], []) := by
  obtain ⟨⟨_, ps⟩, hps, rfl⟩ := Option.map_eq_some_iff.mp (params_val I t body)
  obtain ⟨⟨_, rs⟩, hrs, rfl⟩ := Option.map_eq_some_iff.mp (results_val I t body)
  have hi0 : (Source.index? (k := .type_) I.types (.atom (.id "t_0"))).map Subtype.val =
      some ⟨0⟩ := by
    rw [hT]; exact index_t0 ts
  obtain ⟨⟨_, pi⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp hi0
  have hok : ({ locals := [some "x_0", some "x_1"] } : IdCtx).Ok := by decide
  simp only [Source.typeUse?]
  simp only [hps, hrs]
  simp only [funcHeader]
  have hl : Source.list? (listOf [.atom (.sym "type"), .atom (.id "t_0")]) =
      some ⟨[.atom (.sym "type"), .atom (.id "t_0")], rfl⟩ := rfl
  simp only [hl]
  simp [hi, hF, hok, Source.ensure]

open Silmaril.Wasm Silmaril.Wasm.Text.Core in
theorem func_wax (I : IdCtx) (ts : List (Option String)) (t : Silmaril.Wasm.IntType)
    (e : OpTree) (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.WithUses.func? I (listOf (waxFuncHead t ++ e.srcToks t))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], e.code t⟩ :: selfExports ["run"], { funcs := [some "f_0"] }, []) := by
  obtain ⟨⟨_, pn⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp (exports_run t (e.srcToks t))
  obtain ⟨⟨ti, tp, tus, tsd⟩, htu, htuv⟩ :=
    Option.map_eq_some_iff.mp (typeUse_func I ts t (e.srcToks t) hT hF)
  simp only [Prod.mk.injEq] at htuv
  obtain ⟨rfl, rfl, rfl⟩ := htuv
  have hls : Source.concat? (Source.local? I) (funcHeader t (e.srcToks t)).locals =
      some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
  have hI' : (I ++ { locals := [some "x_0", some "x_1"] ++
                List.map Prod.snd ([] : List (Wasm.ValType × Option String)) }).locals =
      [some "x_0", some "x_1"] := by
    change I.locals ++ _ = _
    rw [hL]; rfl
  obtain ⟨d, hd, hdv⟩ := Option.map_eq_some_iff.mp
    (Silmaril.Wasm.Wax.Full.Decompile.Param.expr_srcToks _ hI' t e)
  have hd' : Source.WithUses.expr?
      (I ++ { locals := [some "x_0", some "x_1"] ++
                List.map Prod.snd ([] : List (Wasm.ValType × Option String)) })
      (funcHeader t (e.srcToks t)).body = some d := hd
  simp only [Source.WithUses.func?, header_func, Option.bind_eq_bind, Option.bind_some, hn, htu,
    hls, List.map_nil, List.append_nil, hOk, dite_true]
  have hx : listOf (waxFuncHead t ++ e.srcToks t) = Wasm.Text.L (.atom (.sym "func") ::
      (Source.idSyntax (funcHeader t (e.srcToks t)).name ++ (funcHeader t (e.srcToks t)).exports ++
        (funcHeader t (e.srcToks t)).typeSyntax ++ (funcHeader t (e.srcToks t)).locals ++
        (funcHeader t (e.srcToks t)).body)) := rfl
  simp only [Prod.mk.injEq] at hdv
  simp only [hd', hx, dite_true, Option.bind, Option.map, hdv.1, hdv.2, List.nil_append]
  rfl

open Silmaril.Wasm Silmaril.Wasm.Text.Core in
theorem func_waxField (I : IdCtx) (ts : List (Option String)) (t : IntType) (e : OpTree)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.WithUses.func? I (listOf (waxFuncHead t ++ waxBody t e))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], e.code t⟩ :: selfExports ["run"], { funcs := [some "f_0"] }, []) := by
  rw [waxBody_eq_srcToks]
  exact func_wax I ts t e hT hF hL hOk

/-! ### The plain cursor (`Source.exprFuel?`, no uses) -/

open Silmaril.Wasm Silmaril.Wasm.Text.Core

theorem pexprFuel_step (f : Nat) (I : IdCtx) (s : String) (xs : List Text.SExp)
    (hs : s ≠ "block" ∧ s ≠ "loop" ∧ s ≠ "if" ∧ s ≠ "try_table") :
    (Source.exprFuel? (f + 1) I (.atom (.sym s) :: xs)).map Subtype.val =
      (Source.plain? I (.atom (.sym s) :: xs)).bind fun p =>
        (Source.exprFuel? f I p.rest).map fun e => p.instruction :: e.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  rw [Source.exprFuel?]
  simp only []
  split
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases Source.plain? I (.atom (.sym s) :: xs) with
    | none => rfl
    | some p =>
      simp only [bind, Option.bind]
      cases Source.exprFuel? f I p.rest <;> rfl

theorem pgroup_step (f : Nat) (I : IdCtx) (s : String) (ys rest : List Text.SExp) (i : Instr)
    (hs : s ≠ "block" ∧ s ≠ "loop" ∧ s ≠ "if" ∧ s ≠ "try_table")
    (hp : (Source.plain? I (.atom (.sym s) :: (ys ++ rest))).map
      (fun p => (p.instruction, p.rest)) = some (i, rest)) :
    (Source.exprFuel? (f + 1) I (.atom (.sym s) :: (ys ++ rest))).map Subtype.val =
      (Source.exprFuel? f I rest).map fun e => i :: e.1 := by
  rw [pexprFuel_step f I s _ hs]
  obtain ⟨p, hp', hpv⟩ := Option.map_eq_some_iff.mp hp
  simp only [Prod.mk.injEq] at hpv
  rw [hp', Option.bind_some, hpv.1, hpv.2]

theorem pmap_prefix {xs : List Text.SExp} {I : IdCtx} (pre : List Instr)
    (X : Option {e : Expr // ExprT I xs e []}) :
    X.map (fun e => pre ++ e.1) = (X.map Subtype.val).map (pre ++ ·) := by
  cases X <;> rfl

open OpTreeSourceParse in
/-- **The plain cursor**: a tree's body tokens are read as exactly its code, then the rest. -/
theorem pcursor (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType) :
    ∀ (e : OpTree) (f : Nat) (rest : List Text.SExp), (e.srcToks t).length ≤ f →
      (Source.exprFuel? f I (e.srcToks t ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - (e.code t).length) I rest).map fun d => e.code t ++ d.1
  | .param k, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [OpTree.srcToks] at hf; omega⟩
    rw [show (OpTree.param k).srcToks t ++ rest = .atom (.sym "local.get") ::
      ([.atom (.id (Wax.Full.Decompile.Convert.localName k.val))] ++ rest) from rfl,
      pgroup_step f' I "local.get" _ rest _ (by decide) (Decompile.Param.plain_leaf I h t k rest)]
    simp [OpTree.code]
  | .bin o a b, f, rest, hf => by
    have hla := code_length_le t a
    have hlb := code_length_le t b
    simp only [OpTree.srcToks, List.length_append, List.length_singleton] at hf
    have e1 : (OpTree.bin o a b).srcToks t ++ rest =
        a.srcToks t ++ (b.srcToks t ++ (.atom (.sym (opKeyword t o)) :: rest)) := by
      simp [OpTree.srcToks]
    rw [e1, pcursor I h t a f _ (by omega), pmap_prefix,
      pcursor I h t b (f - (a.code t).length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - (a.code t).length - (b.code t).length = g + 1 :=
      ⟨f - (a.code t).length - (b.code t).length - 1, by omega⟩
    rw [hg, pmap_prefix (pre := b.code t),
      show (.atom (.sym (opKeyword t o)) :: rest : List Text.SExp) =
        .atom (.sym (opKeyword t o)) :: ([] ++ rest) from rfl,
      pgroup_step g I (opKeyword t o) [] rest _ (opKeyword_ne t o)
        (Decompile.Param.plain_op I t o rest)]
    have e2 : f - ((OpTree.bin o a b).code t).length = g := by
      simp only [OpTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [OpTree.code]

open OpTreeSourceParse in
/-- **The plain expression read**: `Source.expr?` reads a tree's body tokens as its code. -/
theorem pexpr_srcToks (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (e : OpTree) : (Source.expr? I (e.srcToks t)).map Subtype.val = some (e.code t) := by
  unfold Source.expr?
  have hF := foldl_ge (e.srcToks t) 1
  have hl := code_length_le t e
  have := pcursor I h t e
    ((e.srcToks t).foldl (fun n x => n + syntaxNodes x + 1) 1) [] (by omega)
  rw [List.append_nil] at this
  rw [this]
  obtain ⟨g, hg⟩ : ∃ g, (e.srcToks t).foldl (fun n x => n + syntaxNodes x + 1) 1 -
      (e.code t).length = g + 1 :=
    ⟨(e.srcToks t).foldl (fun n x => n + syntaxNodes x + 1) 1 - (e.code t).length - 1, by omega⟩
  rw [hg, show Source.exprFuel? (g + 1) I [] = some ⟨[], .nil⟩ by rw [Source.exprFuel?]]
  simp

/-! ### The production function-field parsers -/

/-- The plain `Source.func?` reads the function field (its type use contributes no uses). -/
theorem func_plain (I : IdCtx) (ts : List (Option String)) (t : IntType)
    (e : OpTree) (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.func? I (listOf (waxFuncHead t ++ e.srcToks t))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], e.code t⟩ :: selfExports ["run"], { funcs := [some "f_0"] }, []) := by
  obtain ⟨⟨_, pn⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp (exports_run t (e.srcToks t))
  obtain ⟨⟨ti, tp, tus, tsd⟩, htu, htuv⟩ :=
    Option.map_eq_some_iff.mp (typeUse_func I ts t (e.srcToks t) hT hF)
  simp only [Prod.mk.injEq] at htuv
  obtain ⟨rfl, rfl, rfl⟩ := htuv
  have hls : Source.concat? (Source.local? I) (funcHeader t (e.srcToks t)).locals =
      some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
  have hI' : (I ++ { locals := [some "x_0", some "x_1"] ++
                List.map Prod.snd ([] : List (Wasm.ValType × Option String)) }).locals =
      [some "x_0", some "x_1"] := by
    change I.locals ++ _ = _
    rw [hL]; rfl
  obtain ⟨⟨_, pd⟩, hd, rfl⟩ := Option.map_eq_some_iff.mp (pexpr_srcToks _ hI' t e)
  have hd' : Source.expr?
      (I ++ { locals := [some "x_0", some "x_1"] ++
                List.map Prod.snd ([] : List (Wasm.ValType × Option String)) })
      (funcHeader t (e.srcToks t)).body = some ⟨e.code t, pd⟩ := hd
  simp only [Source.func?, header_func, Option.bind_eq_bind, Option.bind_some, hn, htu,
    hls, List.map_nil, List.append_nil, hOk, dite_true]
  have hx : listOf (waxFuncHead t ++ e.srcToks t) = Wasm.Text.L (.atom (.sym "func") ::
      (Source.idSyntax (funcHeader t (e.srcToks t)).name ++ (funcHeader t (e.srcToks t)).exports ++
        (funcHeader t (e.srcToks t)).typeSyntax ++ (funcHeader t (e.srcToks t)).locals ++
        (funcHeader t (e.srcToks t)).body)) := rfl
  simp only [hd', hx, dite_true, Option.bind, Option.map]
  rfl

/-- The function field is not an inline import: its body starts with `local.get`. -/
theorem inlineImport_none (I : IdCtx) (t : IntType) (e : OpTree) :
    Source.inlineImportField? I (listOf (waxFuncHead t ++ e.srcToks t)) = none := by
  have hh := header_func t e
  obtain ⟨r, hr⟩ := srcToks_head t e
  rw [hr] at hh ⊢
  simp only [waxFuncHead, List.cons_append] at hh ⊢
  simp only [Source.inlineImportField?, toList?_listOf, hh, Option.bind_eq_bind, Option.bind_some,
    funcHeader]
  rfl

/-- **The production dispatch**: `Source.field?` reads the function field. -/
theorem field_func (I : IdCtx) (ts : List (Option String)) (t : IntType)
    (e : OpTree) (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (listOf (waxFuncHead t ++ e.srcToks t))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], e.code t⟩ :: selfExports ["run"], { funcs := [some "f_0"] }, []) := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp (func_plain I ts t e hT hF hL hOk)
  rw [Source.field?, inlineImport_none, Option.orElse_none, toList?_listOf]
  rw [show waxFuncHead t ++ e.srcToks t =
    .atom (.sym "func") :: ((waxFuncHead t).tail ++ e.srcToks t) from rfl]
  simp only []
  rw [show (List.cons (.atom (.sym "func")) ((waxFuncHead t).tail ++ e.srcToks t)) =
    waxFuncHead t ++ e.srcToks t from rfl, hp]
  simpa using hpv

theorem field_waxField (I : IdCtx) (ts : List (Option String)) (t : IntType)
    (e : OpTree) (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (listOf (waxFuncHead t ++ waxBody t e))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], e.code t⟩ :: selfExports ["run"], { funcs := [some "f_0"] }, []) := by
  rw [waxBody_eq_srcToks]
  exact field_func I ts t e hT hF hL hOk

/-- The locals `func?` adds to the context: the type use's parameter names followed by the
declared locals' names, computed by the production `header?`, `typeUse?` and `local?`. -/
theorem funcLocals_waxField (I : IdCtx) (ts : List (Option String)) (t : IntType)
    (e : OpTree) (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩) :
    (do
      let h ← Source.header? "func" (listOf (waxFuncHead t ++ waxBody t e))
      let tu ← Source.typeUse? I h
      let ls ← Source.concat? (Source.local? I) h.locals
      pure (tu.parameters ++ ls.1.map Prod.snd)) = some [some "x_0", some "x_1"] := by
  obtain ⟨⟨ti, tp, tus, tsd⟩, htu, htuv⟩ :=
    Option.map_eq_some_iff.mp (typeUse_func I ts t (e.srcToks t) hT hF)
  simp only [Prod.mk.injEq] at htuv
  obtain ⟨rfl, rfl, rfl⟩ := htuv
  have hls : Source.concat? (Source.local? I) (funcHeader t (e.srcToks t)).locals =
      some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
  rw [waxBody_eq_srcToks, header_func]
  simp only [Option.bind_eq_bind, Option.bind_some, htu, hls]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc