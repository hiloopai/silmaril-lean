module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesField.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSource.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxField
public import Silmaril.Encoding.Unicode

@[expose] public section

/-! # Proofs: `field?` on one `KTree` function field

* `exports_k`: the export atom's bytes decode (`Unicode.utf8?`) to exactly the name.
* `params_k`, `results_k`, `index_tyNum`, `typeUse_k`: the numeric type use `(type $t_k)` with
  the two named parameters.
* `func_gen`, `field_gen`: the plain `func?` and the production `field?` dispatch, for any body
  that `header?` splits off and `Source.expr?` reads as the code, and that is no inline import.
* `func_k`, `inlineImport_k`, `field_k`: their instances for the flat body, read by
  `kexpr_srcToks`.
* `srcToks_quiet`, `hint_k`: the hint pass.
* `field_kFnTree`, `hint_kFnTree`: the same on the document's field `kFnTree`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesField

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core

private theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

private theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

private theorem typeName_zero : Convert.typeName 0 = "t_0" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

private theorem typeName_one : Convert.typeName 1 = "t_1" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem srcToks_head {t : IntType} : ∀ c : KTree t, ∃ a r, c.srcToks = .atom a :: r
  | .param k => ⟨_, _, rfl⟩
  | .lit b => ⟨_, _, rfl⟩
  | .bin o a b => by
    obtain ⟨x, r, hr⟩ := srcToks_head a
    exact ⟨x, r ++ b.srcToks ++ [.atom (.sym (opKeyword t o))], by simp [KTree.srcToks, hr]⟩
  | .call j a b => by
    obtain ⟨x, r, hr⟩ := srcToks_head a
    exact ⟨x, r ++ b.srcToks ++ [.atom (.sym "call"), .atom (.id (Convert.funcName j))],
      by simp [KTree.srcToks, hr]⟩

/-- **Source check: the header.** `header? "func"` splits the field into its parts. -/
theorem header_k (i : Nat) (f : KFn) (name : String) (xs : List SExp)
    (hh : ∃ a r, xs = .atom a :: r) :
    Source.header? "func" (listOf (kFnHead i f name ++ xs)) = some (kFuncHeader i f name xs) := by
  obtain ⟨a, r, rfl⟩ := hh
  obtain ⟨t, c⟩ := f
  rw [Source.header?, toList?_listOf]
  cases t <;> rfl

theorem list_listOf (xs : List SExp) : Source.list? (listOf xs) = some ⟨xs, rfl⟩ := by
  simp [Source.list?, toList?_listOf, bind, Option.bind]

/-- **Export bytes.** The export atom's bytes decode back to exactly the name. -/
theorem exports_k (name : String) :
    (Source.exports? [listOf [.atom (.sym "export"), .atom (.str name.toUTF8.data.toList)]]).map
      Subtype.val = some [name] := by
  have hu : Unicode.utf8? name.toUTF8.data.toList = some name := Unicode.utf8?_utf8 name
  have hl := list_listOf [.atom (.sym "export"), .atom (.str name.toUTF8.data.toList)]
  have hu' : Unicode.utf8? name.toByteArray.data.toList = some name := hu
  simp only [Source.exports?, Source.mapCertified, hl, bind, Option.bind]
  simp [hu']
  rfl

/-- **Named parameters.** The two `param` lists read as `$x_0`, `$x_1` of the width's type. -/
theorem params_k (I : IdCtx) (i : Nat) (f : KFn) (name : String) (body : List SExp) :
    (Source.concat? (Source.param? I) (kFuncHeader i f name body).params).map Subtype.val =
      some [(.num (.int f.1), some "x_0"), (.num (.int f.1), some "x_1")] := by
  obtain ⟨t, c⟩ := f
  simp only [kFuncHeader]
  rw [localName_zero, localName_one]
  cases t <;> rfl

theorem results_k (I : IdCtx) (i : Nat) (f : KFn) (name : String) (body : List SExp) :
    (Source.concat? (Source.result? I) (kFuncHeader i f name body).results).map Subtype.val =
      some [.num (.int f.1)] := by
  obtain ⟨t, c⟩ := f
  cases t <;> rfl

/-- **Named type index.** `$t_k` resolves to `k` when the type names start `t_0`, `t_1`. -/
theorem index_tyNum {k : IndexKind} (t : IntType) (ts : List (Option String)) :
    (Source.index? (k := k) (some "t_0" :: some "t_1" :: ts)
      (.atom (.id (Convert.typeName (tyNum t))))).map Subtype.val = some ⟨(tyIdx t).1⟩ := by
  cases t
  · rw [show tyNum .i32 = 0 from rfl, typeName_zero]; rfl
  · rw [show tyNum .i64 = 1 from rfl, typeName_one]; rfl

/-- **The numeric type use.** `(type $t_k)` with the two named parameters and the result reads
as type index `tyNum f.1`, binding `x_0`, `x_1`. The source check is that type `tyNum f.1` of
the context is `[T T] → [T]`, which the parser verifies against the explicit parameters. -/
theorem typeUse_k (I : IdCtx) (ts : List (Option String)) (i : Nat) (f : KFn) (name : String)
    (body : List SExp) (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hF : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩) :
    (Source.typeUse? I (kFuncHeader i f name body)).map
        (fun tu => (tu.index, tu.parameters, tu.uses)) =
      some ((tyIdx f.1), [some "x_0", some "x_1"], []) := by
  obtain ⟨⟨_, ps⟩, hps, rfl⟩ := Option.map_eq_some_iff.mp (params_k I i f name body)
  obtain ⟨⟨_, rs⟩, hrs, rfl⟩ := Option.map_eq_some_iff.mp (results_k I i f name body)
  have hi0 : (Source.index? (k := .type_) I.types
      (.atom (.id (Convert.typeName (tyNum f.1))))).map Subtype.val = some (tyIdx f.1) := by
    rw [hT]; exact index_tyNum f.1 ts
  obtain ⟨⟨_, pi⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp hi0
  have hok : ({ locals := [some "x_0", some "x_1"] } : IdCtx).Ok := by decide
  simp only [Source.typeUse?]
  simp only [hps, hrs]
  simp only [kFuncHeader]
  simp only [list_listOf]
  simp [hi, hF, hok, Source.ensure]

/-- **The plain function field, for any body** `xs` that `header? "func"` splits off (`hh`) and
that `Source.expr?` reads as `f.2.code` in the parameters' context with the function names
`kFuncNames n` (`hx`). The other source checks are `func_k`'s. -/
theorem func_gen (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : KFn) (name : String)
    (xs : List SExp)
    (hh : Source.header? "func" (listOf (kFnHead i f name ++ xs)) =
      some (kFuncHeader i f name xs))
    (hxs : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] → J.funcs = kFuncNames n →
      (Source.expr? J xs).map Subtype.val = some f.2.code)
    (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n)
    (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.func? I (listOf (kFnHead i f name ++ xs))).map Subtype.val =
      some (kFnDecls f name, { funcs := [some (Convert.funcName i)] }, []) := by
  obtain ⟨⟨_, pn⟩, hnm, hnv⟩ := Option.map_eq_some_iff.mp (exports_k name)
  change _ = [name] at hnv
  subst hnv
  obtain ⟨⟨ti, tp, tus, tsd⟩, htu, htuv⟩ :=
    Option.map_eq_some_iff.mp (typeUse_k I ts i f name xs hT hFT)
  simp only [Prod.mk.injEq] at htuv
  obtain ⟨rfl, rfl, rfl⟩ := htuv
  have hls : Source.concat? (Source.local? I) (kFuncHeader i f name xs).locals =
      some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
  have hJL : (I ++ { locals := [some "x_0", some "x_1"] ++
                List.map Prod.snd ([] : List (Wasm.ValType × Option String)) }).locals =
      [some "x_0", some "x_1"] := by
    change I.locals ++ _ = _
    rw [hL]; rfl
  have hJF : (I ++ { locals := [some "x_0", some "x_1"] ++
                List.map Prod.snd ([] : List (Wasm.ValType × Option String)) }).funcs =
      kFuncNames n := by
    change I.funcs ++ [] = _
    rw [hFn, List.append_nil]
  obtain ⟨⟨v, pd⟩, hd, hv⟩ := Option.map_eq_some_iff.mp (hxs _ hJL hJF)
  change v = f.2.code at hv
  subst v
  have hd' : Source.expr?
      (I ++ { locals := [some "x_0", some "x_1"] ++
                List.map Prod.snd ([] : List (Wasm.ValType × Option String)) })
      (kFuncHeader i f name xs).body = some ⟨f.2.code, pd⟩ := hd
  have hnm' : Source.exports? (kFuncHeader i f name xs).exports = some ⟨[name], pn⟩ :=
    hnm
  simp only [Source.func?, hh, Option.bind_eq_bind,
    Option.bind_some, hnm', htu, hls, List.map_nil, List.append_nil, hOk, dite_true]
  have hx : listOf (kFnHead i f name ++ xs) = Wasm.Text.L (.atom (.sym "func") ::
      (Source.idSyntax (kFuncHeader i f name xs).name ++
        (kFuncHeader i f name xs).exports ++
        (kFuncHeader i f name xs).typeSyntax ++
        (kFuncHeader i f name xs).locals ++
        (kFuncHeader i f name xs).body)) := rfl
  simp only [hd', hx, dite_true, Option.bind, Option.map]
  rfl

/-- **The plain function field.** `Source.func?` reads function `i`'s field as its declarations.
Source checks (hypotheses): the type names and type `tyNum f.1` of `I` (`hT`, `hFT`), no
enclosing locals (`hL`), the function names `kFuncNames n` with `n ≤ 2^32` (`hFn`, `hn`), every
call below `n` (`hc`), and the parameters' context well formed (`hOk`). -/
theorem func_k (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : KFn) (name : String)
    (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32)
    (hc : f.2.callsBelow n = true) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.func? I (listOf (kFnHead i f name ++ f.2.srcToks))).map Subtype.val =
      some (kFnDecls f name, { funcs := [some (Convert.funcName i)] }, []) :=
  func_gen I ts n i f name f.2.srcToks (header_k i f name f.2.srcToks (srcToks_head f.2))
    (fun J hJL hJF => kexpr_srcToks J hJL n hJF hn f.2 hc) hT hFT hL hFn hOk

/-- The field is not an inline import: its body starts with an atom. -/
theorem inlineImport_k (I : IdCtx) (i : Nat) (f : KFn) (name : String) (xs : List SExp)
    (hh : ∃ a r, xs = .atom a :: r) :
    Source.inlineImportField? I (listOf (kFnHead i f name ++ xs)) = none := by
  have hh' := header_k i f name xs hh
  obtain ⟨⟨_, pn⟩, hnm, hnv⟩ := Option.map_eq_some_iff.mp (exports_k name)
  change _ = [name] at hnv
  subst hnv
  obtain ⟨a, r, rfl⟩ := hh
  simp only [kFnHead, List.cons_append] at hh' ⊢
  simp only [Source.inlineImportField?, toList?_listOf, hh', Option.bind_eq_bind,
    Option.bind_some, kFuncHeader, hnm]
  rfl

/-- **The production dispatch, for any body** behind `func_gen`'s interface that is not an inline
import (`hi`). -/
theorem field_gen (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : KFn) (name : String)
    (xs : List SExp)
    (hh : Source.header? "func" (listOf (kFnHead i f name ++ xs)) =
      some (kFuncHeader i f name xs))
    (hxs : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] → J.funcs = kFuncNames n →
      (Source.expr? J xs).map Subtype.val = some f.2.code)
    (hi : Source.inlineImportField? I (listOf (kFnHead i f name ++ xs)) = none)
    (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n)
    (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (listOf (kFnHead i f name ++ xs))).map Subtype.val =
      some (kFnDecls f name, { funcs := [some (Convert.funcName i)] }, []) := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp
    (func_gen I ts n i f name xs hh hxs hT hFT hL hFn hOk)
  rw [Source.field?, hi, Option.orElse_none, toList?_listOf]
  rw [show kFnHead i f name ++ xs =
    .atom (.sym "func") :: ((kFnHead i f name).tail ++ xs) from rfl]
  simp only []
  rw [show (List.cons (.atom (.sym "func")) ((kFnHead i f name).tail ++ xs)) =
    kFnHead i f name ++ xs from rfl, hp]
  simpa using hpv

/-- **The production dispatch.** `Source.field?` tries `inlineImportField?` (which fails), then
reads the `func` field with the plain `func?`, under `func_k`'s source checks. -/
theorem field_k (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : KFn) (name : String)
    (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32)
    (hc : f.2.callsBelow n = true) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (listOf (kFnHead i f name ++ f.2.srcToks))).map Subtype.val =
      some (kFnDecls f name, { funcs := [some (Convert.funcName i)] }, []) :=
  field_gen I ts n i f name f.2.srcToks (header_k i f name f.2.srcToks (srcToks_head f.2))
    (fun J hJL hJF => kexpr_srcToks J hJL n hJF hn f.2 hc)
    (inlineImport_k I i f name f.2.srcToks (srcToks_head f.2)) hT hFT hL hFn hOk

open OpTreeWaxContext in
/-- Every body token is quiet: no block, loop, `if`, `try_table` or indirect-call keyword. -/
theorem srcToks_quiet {t : IntType} : ∀ (c : KTree t), ∀ x ∈ c.srcToks, Quiet x
  | .param k, x, hx => by
    simp only [KTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl ⟨_, rfl, by decide⟩
    · exact .inr ⟨_, rfl⟩
  | .lit b, x, hx => by
    simp only [KTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl ⟨_, rfl, by cases t <;> decide⟩
    · exact CTreeWaxField.spelling_quiet b
  | .bin o a b, x, hx => by
    simp only [KTree.srcToks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with (hx | hx) | rfl
    · exact srcToks_quiet a x hx
    · exact srcToks_quiet b x hx
    · exact opKeyword_quiet t o
  | .call j a b, x, hx => by
    simp only [KTree.srcToks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with (hx | hx) | rfl | rfl
    · exact srcToks_quiet a x hx
    · exact srcToks_quiet b x hx
    · exact .inl ⟨_, rfl, by decide⟩
    · exact .inr ⟨_, rfl⟩

open OpTreeWaxContext in
/-- **The hint pass.** `fieldHintAt` names function `i` and contributes no implicit types. -/
theorem hint_k (R : IdCtx) (i : Nat) (f : KFn) (name : String) :
    Source.fieldHintAt R (listOf (kFnHead i f name ++ f.2.srcToks)) =
      ({ funcs := [some (Convert.funcName i)] }, []) := by
  have hh' := header_k i f name f.2.srcToks (srcToks_head f.2)
  have hq' := hints_quiet R (f.2.srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1) f.2.srcToks
    (srcToks_quiet f.2)
  obtain ⟨a, r, hr⟩ := srcToks_head f.2
  rw [hr] at hh' hq' ⊢
  simp only [kFnHead, List.cons_append] at hh' ⊢
  simp only [Source.fieldHintAt, toList?_listOf, hh']
  have hi : Source.headed "import" (.atom a) = false := rfl
  simp only [Source.signatureHeader, kFuncHeader, Source.syntaxTypeHints, hi, hq',
    Bool.false_eq_true, ite_false, Option.isNone_some, List.nil_append]

/-- `field_k` on the document's own field `kFnTree`, whose body atoms are the source tokens. -/
theorem field_kFnTree (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : KFn)
    (name : String) (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32)
    (hc : f.2.callsBelow n = true) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (kFnTree i f name)).map Subtype.val =
      some (kFnDecls f name, { funcs := [some (Convert.funcName i)] }, []) := by
  rw [kFnTree, flatAtoms_ktcode]
  exact field_k I ts n i f name hT hFT hL hFn hn hc hOk

theorem hint_kFnTree (R : IdCtx) (i : Nat) (f : KFn) (name : String) :
    Source.fieldHintAt R (kFnTree i f name) = ({ funcs := [some (Convert.funcName i)] }, []) := by
  rw [kFnTree, flatAtoms_ktcode]
  exact hint_k R i f name

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesField
