module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFolded.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesField
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatModule

@[expose] public section

/-! # Proofs: folded `KTree` function fields and the folded document

* Head facts: `kHead`, `ftree_sexp`, `head_ne`, `headed_ftree`. A folded body's head is
  `local.get`, a `t.const` keyword, an operator mnemonic or `call`, so it is none of `export`,
  `type`, `param`, `result`, `local`, `import`.
* Field source checks: `header_one`, `header_folded` (the header split), `inlineImport_ftree`,
  `inlineImport_folded` (no inline import), `field_folded` (production `field?`, through
  `KTreesField.field_gen` and `KTreesFolded.expr_ftree`).
* Hint pass: `DeepQuiet`, `hints_deepQuiet`, `deepQuiet_ftree`, `hint_folded`.
* Module: `family_folded`, `module_folded`, `parseSupported_folded`, through
  `KTreesWatModule.module_gen`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesField

/-- The head keyword of a folded tree's node. -/
def kHead {t : IntType} : KTree t → String
  | .param _ => "local.get"
  | .lit _ => constKw t
  | .bin o _ _ => opKeyword t o
  | .call _ _ _ => "call"

theorem ftree_sexp {t : IntType} (c : KTree t) :
    ∃ rest, c.ftree.sexp = listOf (.atom (.sym (kHead c)) :: rest) := by
  cases c <;> exact ⟨_, rfl⟩

/-- The head keyword is none of the field-header keywords. -/
theorem head_ne {t : IntType} (c : KTree t) (kw : String)
    (hkw : kw ∈ ["export", "type", "param", "result", "local", "import"]) : kHead c ≠ kw := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkw
  cases c with
  | param _ =>
    simp only [kHead]
    rcases hkw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | lit _ =>
    simp only [kHead]
    cases t <;> rcases hkw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | bin o _ _ =>
    simp only [kHead]
    cases t <;> cases o <;> (try cases ‹Signedness›) <;>
      rcases hkw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | call _ _ _ =>
    simp only [kHead]
    rcases hkw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem headed_ftree {t : IntType} (c : KTree t) (kw : String)
    (hkw : kw ∈ ["export", "type", "param", "result", "local", "import"]) :
    Source.headed kw c.ftree.sexp = false := by
  obtain ⟨rest, h⟩ := ftree_sexp c
  rw [h, Source.headed, toList?_listOf]
  simpa using head_ne c kw hkw

/-- `header? "func"` splits off a body that starts with a folded item whose head is no header
keyword, whatever follows it. -/
theorem header_one (i : Nat) (f : KFn) (name : String) (k : String) (rest : List SExp)
    (r : List SExp) (hk : k ∈ ["export", "type", "param", "result", "local", "import"] → False) :
    Source.header? "func" (listOf (kFnHead i f name ++ listOf (.atom (.sym k) :: rest) :: r)) =
      some (kFuncHeader i f name (listOf (.atom (.sym k) :: rest) :: r)) := by
  have hr : k ≠ "result" := fun h => hk (by simp [h])
  have hl : k ≠ "local" := fun h => hk (by simp [h])
  obtain ⟨t, c⟩ := f
  rw [Source.header?, toList?_listOf]
  cases t <;> simp [kFnHead, kFuncHeader, Source.stripId, Source.headed, toList?,
    typeWord, hr, hl]

/-- **Source check: the header.** The folded body is split off as the field's body. -/
theorem header_folded (i : Nat) (f : KFn) (name : String) :
    Source.header? "func" (listOf (kFnHead i f name ++ [f.2.ftree.sexp])) =
      some (kFuncHeader i f name [f.2.ftree.sexp]) := by
  obtain ⟨rest, h⟩ := ftree_sexp f.2
  rw [h]
  exact header_one i f name _ rest [] fun hm => head_ne f.2 _ hm rfl

theorem inlineImport_ftree {t : IntType} (c : KTree t) :
    Source.inlineImport? c.ftree.sexp = none := by
  obtain ⟨rest, h⟩ := ftree_sexp c
  have hk : kHead c ≠ "import" := head_ne c "import" (by simp)
  rw [h]
  unfold Source.inlineImport?
  rw [toList?_listOf]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i heq
    simp only [List.cons.injEq, Formats.SExp2.atom.injEq, Atom.sym.injEq] at heq
    exact absurd heq.1 hk
  · rfl

/-- The folded field is not an inline import: its body is no `(import …)`. -/
theorem inlineImport_folded (I : IdCtx) (i : Nat) (f : KFn) (name : String) :
    Source.inlineImportField? I (listOf (kFnHead i f name ++ [f.2.ftree.sexp])) = none := by
  have hh' := header_folded i f name
  have hi := inlineImport_ftree f.2
  obtain ⟨⟨_, pn⟩, hnm, hnv⟩ := Option.map_eq_some_iff.mp (KTreesField.exports_k name)
  change _ = [name] at hnv
  subst hnv
  simp only [kFnHead, List.cons_append] at hh' ⊢
  simp only [Source.inlineImportField?, toList?_listOf, hh', Option.bind_eq_bind,
    Option.bind_some, kFuncHeader, hnm, hi, Option.bind_none]

/-- **The folded field**: production `field?` reads it as the function's declarations. -/
theorem field_folded (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : KFn)
    (name : String) (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32)
    (hc : f.2.callsBelow n = true) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (kFnFoldedTree i f name)).map Subtype.val =
      some (kFnDecls f name, { funcs := [some (Convert.funcName i)] }, []) :=
  field_gen I ts n i f name [f.2.ftree.sexp] (header_folded i f name)
    (fun J hJL hJF => expr_ftree J hJL n hJF hn f.2 hc) (inlineImport_folded I i f name)
    hT hFT hL hFn hOk

/-! ## The hint pass on nested lists -/

open OpTreeWaxContext in
/-- Deeply quiet: a quiet token, or a list of deeply quiet items. -/
inductive DeepQuiet : SExp → Prop
  | quiet {x : SExp} : Quiet x → DeepQuiet x
  | list (ys : List SExp) : (∀ y ∈ ys, DeepQuiet y) → DeepQuiet (listOf ys)

open OpTreeWaxContext in
/-- The hint pass finds no signature in deeply quiet syntax, at any fuel. -/
theorem hints_deepQuiet (R : IdCtx) :
    ∀ (f : Nat) (xs : List SExp), (∀ x ∈ xs, DeepQuiet x) → Source.syntaxTypeHintsFuel f R xs = []
  | 0, _, _ => by simp [Source.syntaxTypeHintsFuel]
  | _ + 1, [], _ => by simp [Source.syntaxTypeHintsFuel]
  | f + 1, x :: xs, h => by
    have ih := hints_deepQuiet R f xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases h x List.mem_cons_self with
    | quiet hq =>
      rcases hq with ⟨s, rfl, h1, h2, h3, h4, h5, h6⟩ | ⟨n, rfl⟩
      · simp [Source.syntaxTypeHintsFuel, ih, toList?, h1, h2, h3, h4, h5, h6]
      · simp [Source.syntaxTypeHintsFuel, ih, toList?]
    | list ys hys =>
      have ihy := hints_deepQuiet R f ys hys
      cases ys with
      | nil => simpa [Source.syntaxTypeHintsFuel, ih, toList?] using ihy
      | cons y ys' =>
        rw [listOf_cons]
        simp [Source.syntaxTypeHintsFuel, ih, ihy, toList?, toList?_listOf]

open OpTreeWaxContext in
/-- Every generated folded body is deeply quiet. -/
theorem deepQuiet_ftree {t : IntType} : ∀ c : KTree t, DeepQuiet c.ftree.sexp
  | .param k => by
    show DeepQuiet (listOf [.atom (.sym "local.get"), .atom (.id (Convert.localName k.val))])
    refine .list _ fun y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact .quiet (.inl ⟨_, rfl, by decide⟩)
    · exact .quiet (.inr ⟨_, rfl⟩)
  | .lit b => by
    show DeepQuiet (listOf [.atom (.sym (constKw t)), .atom (.sym (Literal.intSpelling b))])
    refine .list _ fun y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact .quiet (.inl ⟨_, rfl, by cases t <;> decide⟩)
    · exact .quiet (CTreeWaxField.spelling_quiet b)
  | .bin o a b => by
    show DeepQuiet (listOf [.atom (.sym (opKeyword t o)), a.ftree.sexp, b.ftree.sexp])
    refine .list _ fun y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact .quiet (opKeyword_quiet t o)
    · exact deepQuiet_ftree a
    · exact deepQuiet_ftree b
  | .call j a b => by
    show DeepQuiet (listOf [.atom (.sym "call"), .atom (.id (Convert.funcName j)), a.ftree.sexp,
      b.ftree.sexp])
    refine .list _ fun y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact .quiet (.inl ⟨_, rfl, by decide⟩)
    · exact .quiet (.inr ⟨_, rfl⟩)
    · exact deepQuiet_ftree a
    · exact deepQuiet_ftree b

/-- **The hint pass** on the folded field names function `i` and adds no implicit types. -/
theorem hint_folded (R : IdCtx) (i : Nat) (f : KFn) (name : String) :
    Source.fieldHintAt R (kFnFoldedTree i f name) =
      ({ funcs := [some (Convert.funcName i)] }, []) := by
  have hh' := header_folded i f name
  have hq' := hints_deepQuiet R ([f.2.ftree.sexp].foldl (fun n x => n + syntaxNodes x + 1) 1)
    [f.2.ftree.sexp] (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      exact hy ▸ deepQuiet_ftree f.2)
  have hi : Source.headed "import" f.2.ftree.sexp = false := headed_ftree f.2 "import" (by simp)
  rw [kFnFoldedTree]
  simp only [kFnHead, List.cons_append] at hh' ⊢
  simp only [Source.fieldHintAt, toList?_listOf, hh']
  simp only [Source.signatureHeader, kFuncHeader, Source.syntaxTypeHints, hi, hq',
    Bool.false_eq_true, ite_false, Option.isNone_some, List.nil_append]

/-! ## The module -/

open KTreesWatModule in
/-- The folded field is a field family. -/
theorem family_folded : FieldFamily kFnFoldedTree :=
  ⟨fun R i f name => hint_folded R i f name, fun n i f name hn hc =>
    field_folded (kCtx n) [] n i f name rfl (functionType_kCtx _ _) rfl rfl hn hc
      (kCtx_locals_ok _)⟩

open KTreesWatModule in
theorem module_folded (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    (Source.module? (ktreesFoldedDoc fs)).map Subtype.val = some (ktreesMod fs) :=
  module_gen kFnFoldedTree family_folded fs hn hc

open KTreesWatModule in
theorem parseSupported_folded (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    parseSupported? (ktreesFoldedDoc fs) = some (ktreesMod fs) :=
  parseSupported_gen kFnFoldedTree family_folded fs hn hc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule
