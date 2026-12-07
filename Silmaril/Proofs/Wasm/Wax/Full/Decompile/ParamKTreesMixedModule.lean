module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixed.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesFoldedModule

@[expose] public section

/-! # Proofs: mixed-body function fields and documents

* `FirstOK`, `first_item`: a plan's first token is a flat atom or a folded item headed by a
  mnemonic that is no header keyword.
* Source checks: `header_mix` (through `KTreesField.header_k` or `header_one`),
  `inlineImport_first`, `inlineImport_mix`, `headed_import_first`.
* Hint pass: `deepQuiet_toks`, `hint_mix`.
* Field and module: `field_mix` (through `KTreesField.field_gen` and `expr_mix`), `family_mix`,
  `module_mix`, `parseSupported_mix` (through `KTreesWatModule.module_gen`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule

/-- The first item of a plan's tokens: a flat atom, or a folded item headed by a mnemonic that is
no header keyword. -/
def FirstOK (x : SExp) : Prop :=
  (∃ a, x = .atom a) ∨
    ∃ k rest, x = listOf (.atom (.sym k) :: rest) ∧
      (k ∈ ["export", "type", "param", "result", "local", "import"] → False)

theorem first_item {t : IntType} : ∀ {c : KTree t} (m : KMix c),
    ∃ x r, m.toks = x :: r ∧ FirstOK x
  | _, .fold c => by
    obtain ⟨rest, h⟩ := ftree_sexp c
    exact ⟨_, [], by rw [KMix.toks, h], .inr ⟨_, rest, rfl, fun hm => head_ne c _ hm rfl⟩⟩
  | _, .param _ => ⟨_, _, rfl, .inl ⟨_, rfl⟩⟩
  | _, .lit _ => ⟨_, _, rfl, .inl ⟨_, rfl⟩⟩
  | _, .bin o ma mb => by
    obtain ⟨x, r, h, hx⟩ := first_item ma
    exact ⟨x, r ++ mb.toks ++ [.atom (.sym (opKeyword t o))], by simp [KMix.toks, h], hx⟩
  | _, .call j ma mb => by
    obtain ⟨x, r, h, hx⟩ := first_item ma
    exact ⟨x, r ++ mb.toks ++ [.atom (.sym "call"), .atom (.id (Convert.funcName j))],
      by simp [KMix.toks, h], hx⟩

/-- **Source check: the header.** The plan's tokens are split off as the field's body. -/
theorem header_mix (i : Nat) (f : KFn) (name : String) (m : KMix f.2) :
    Source.header? "func" (listOf (kFnHead i f name ++ m.toks)) =
      some (kFuncHeader i f name m.toks) := by
  obtain ⟨x, r, h, hx⟩ := first_item m
  rw [h]
  rcases hx with ⟨a, rfl⟩ | ⟨k, rest, rfl, hk⟩
  · exact KTreesField.header_k i f name _ ⟨a, r, rfl⟩
  · exact header_one i f name k rest r hk

theorem inlineImport_first {x : SExp} (hx : FirstOK x) : Source.inlineImport? x = none := by
  rcases hx with ⟨a, rfl⟩ | ⟨k, rest, rfl, hk⟩
  · rfl
  · have hk' : k ≠ "import" := fun h => hk (by simp [h])
    unfold Source.inlineImport?
    rw [toList?_listOf]
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i heq
      simp only [List.cons.injEq, Formats.SExp2.atom.injEq, Atom.sym.injEq] at heq
      exact absurd heq.1 hk'
    · rfl

theorem headed_import_first {x : SExp} (hx : FirstOK x) : Source.headed "import" x = false := by
  rcases hx with ⟨a, rfl⟩ | ⟨k, rest, rfl, hk⟩
  · rfl
  · have hk' : k ≠ "import" := fun h => hk (by simp [h])
    rw [Source.headed, toList?_listOf]
    simpa using hk'

/-- The mixed field is not an inline import. -/
theorem inlineImport_mix (I : IdCtx) (i : Nat) (f : KFn) (name : String) (m : KMix f.2) :
    Source.inlineImportField? I (listOf (kFnHead i f name ++ m.toks)) = none := by
  have hh' := header_mix i f name m
  obtain ⟨x, r, h, hx⟩ := first_item m
  have hi := inlineImport_first hx
  obtain ⟨⟨_, pn⟩, hnm, hnv⟩ := Option.map_eq_some_iff.mp (KTreesField.exports_k name)
  change _ = [name] at hnv
  subst hnv
  rw [h] at hh' ⊢
  simp only [kFnHead, List.cons_append] at hh' ⊢
  simp only [Source.inlineImportField?, toList?_listOf, hh', Option.bind_eq_bind,
    Option.bind_some, kFuncHeader, hnm, hi, Option.bind_none]

open OpTreeWaxContext in
/-- Every token of a plan is deeply quiet. -/
theorem deepQuiet_toks {t : IntType} : ∀ {c : KTree t} (m : KMix c), ∀ x ∈ m.toks, DeepQuiet x
  | _, .fold c, x, hx => by
    simp only [KMix.toks, List.mem_singleton] at hx
    exact hx ▸ deepQuiet_ftree c
  | _, .param _, x, hx => by
    simp only [KMix.toks, KTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .quiet (.inl ⟨_, rfl, by decide⟩)
    · exact .quiet (.inr ⟨_, rfl⟩)
  | _, .lit b, x, hx => by
    simp only [KMix.toks, KTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .quiet (.inl ⟨_, rfl, by cases t <;> decide⟩)
    · exact .quiet (CTreeWaxField.spelling_quiet b)
  | _, .bin o ma mb, x, hx => by
    simp only [KMix.toks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | rfl
    · exact deepQuiet_toks ma x hx
    · exact deepQuiet_toks mb x hx
    · exact .quiet (opKeyword_quiet t o)
  | _, .call j ma mb, x, hx => by
    simp only [KMix.toks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | rfl | rfl
    · exact deepQuiet_toks ma x hx
    · exact deepQuiet_toks mb x hx
    · exact .quiet (.inl ⟨_, rfl, by decide⟩)
    · exact .quiet (.inr ⟨_, rfl⟩)

/-- **The hint pass** on a mixed field names function `i` and adds no implicit types. -/
theorem hint_mix (R : IdCtx) (i : Nat) (f : KFn) (name : String) (m : KMix f.2) :
    Source.fieldHintAt R (listOf (kFnHead i f name ++ m.toks)) =
      ({ funcs := [some (Convert.funcName i)] }, []) := by
  have hh' := header_mix i f name m
  have hq' := hints_deepQuiet R (m.toks.foldl (fun n x => n + syntaxNodes x + 1) 1) m.toks
    (deepQuiet_toks m)
  obtain ⟨x, r, h, hx⟩ := first_item m
  have hi := headed_import_first hx
  rw [h] at hh' hq' ⊢
  simp only [kFnHead, List.cons_append] at hh' ⊢
  simp only [Source.fieldHintAt, toList?_listOf, hh']
  simp only [Source.signatureHeader, kFuncHeader, Source.syntaxTypeHints, hi, hq',
    Bool.false_eq_true, ite_false, Option.isNone_some, List.nil_append]

/-- **The mixed field** through production `field?`. -/
theorem field_mix (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : KFn) (name : String)
    (m : KMix f.2) (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32)
    (hc : f.2.callsBelow n = true) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (listOf (kFnHead i f name ++ m.toks))).map Subtype.val =
      some (kFnDecls f name, { funcs := [some (Convert.funcName i)] }, []) :=
  KTreesField.field_gen I ts n i f name m.toks (header_mix i f name m)
    (fun J hJL hJF => expr_mix J hJL n hJF hn m hc) (inlineImport_mix I i f name m)
    hT hFT hL hFn hOk

/-! ## The module -/

open KTreesWatModule in
theorem family_mix (P : (f : KFn) → KMix f.2) : FieldFamily (kFnMixedTree P) :=
  ⟨fun R i f name => hint_mix R i f name (P f), fun n i f name hn hc =>
    field_mix (kCtx n) [] n i f name (P f) rfl (functionType_kCtx _ _) rfl rfl hn hc
      (kCtx_locals_ok _)⟩

open KTreesWatModule in
theorem module_mix (P : (f : KFn) → KMix f.2) (fs : List (String × KFn))
    (hn : fs.length ≤ 2 ^ 32) (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    (Source.module? (ktreesMixedDoc P fs)).map Subtype.val = some (ktreesMod fs) :=
  module_gen (kFnMixedTree P) (family_mix P) fs hn hc

open KTreesWatModule in
theorem parseSupported_mix (P : (f : KFn) → KMix f.2) (fs : List (String × KFn))
    (hn : fs.length ≤ 2 ^ 32) (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    parseSupported? (ktreesMixedDoc P fs) = some (ktreesMod fs) :=
  parseSupported_gen (kFnMixedTree P) (family_mix P) fs hn hc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule
