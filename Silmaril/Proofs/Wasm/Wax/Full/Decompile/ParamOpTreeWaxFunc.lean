module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Thms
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

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc