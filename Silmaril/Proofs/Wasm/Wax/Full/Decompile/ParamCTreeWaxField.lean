module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxContext
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxModule
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxLex.Thms

@[expose] public section

/-! # Proofs: the function field, `module?` and `parseSupported?` for constant trees

* `header_gen`, `func_plain_gen`, `inlineImport_gen`, `field_gen`, `hint_gen`: the operator-tree
  function-field proofs (#8794, #8811), restated for **any** body tokens that start with an atom
  and that `Source.expr?` reads as a given code in the parameters' context. The header,
  export, type-use and locals steps are the existing `OpTreeWaxFunc` lemmas, which do not depend
  on the body.
* `csrcToks_head`, `csrcToks_quiet`, `cfield`, `chint`: the instance for constant trees, using
  #8828's cursor `cexpr_srcToks`. A spelling contains only digits and `-`
  (`intSpelling_chars`), so it is none of the block or indirect-call keywords (`spelling_quiet`).
* `cprovisional_eq`, `cfields_val`, `crefined_eq`: `module?` runs both passes in the shared
  `passCtx t`, as for operator trees.
* `field_eq_gen`, `fields_gen_val`, `provisional_gen`, `refined_gen`, `ordered_gen`,
  `startCount_gen`, `moduleFields_gen`, `module_gen`, `parseCanonical_gen`, `parseSupported_gen`:
  `module?` and `parseSupported?` on `oneFuncWaxTree t xs`, for any body behind the interface
  (`hh`, `hq`, `hx`), with #8806's `bind_of_val`.
* `cmodule`, `cparseCanonical`, `cparseSupported`: their constant-tree instances.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open OpTreeWaxFunc OpTreeWaxContext OpTreeWaxModule

/-! ## The function field, for any body tokens that start with an atom -/

theorem header_gen (t : IntType) (xs : List SExp) (hh : ∃ a r, xs = .atom a :: r) :
    Source.header? "func" (listOf (waxFuncHead t ++ xs)) = some (funcHeader t xs) := by
  obtain ⟨a, r, rfl⟩ := hh
  rw [Source.header?, toList?_listOf]
  cases t <;> rfl

theorem func_plain_gen (I : IdCtx) (ts : List (Option String)) (t : IntType) (xs : List SExp)
    (cd : List Instr) (hh : ∃ a r, xs = .atom a :: r)
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.func? I (listOf (waxFuncHead t ++ xs))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], cd⟩ :: selfExports ["run"], { funcs := [some "f_0"] }, []) := by
  obtain ⟨⟨_, pn⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp (exports_run t xs)
  obtain ⟨⟨ti, tp, tus, tsd⟩, htu, htuv⟩ :=
    Option.map_eq_some_iff.mp (typeUse_func I ts t xs hT hF)
  simp only [Prod.mk.injEq] at htuv
  obtain ⟨rfl, rfl, rfl⟩ := htuv
  have hls : Source.concat? (Source.local? I) (funcHeader t xs).locals =
      some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
  have hI' : (I ++ { locals := [some "x_0", some "x_1"] ++
                List.map Prod.snd ([] : List (Wasm.ValType × Option String)) }).locals =
      [some "x_0", some "x_1"] := by
    change I.locals ++ _ = _
    rw [hL]; rfl
  obtain ⟨⟨v, pd⟩, hd, hv⟩ := Option.map_eq_some_iff.mp (hx _ hI')
  change v = cd at hv
  subst v
  have hd' : Source.expr?
      (I ++ { locals := [some "x_0", some "x_1"] ++
                List.map Prod.snd ([] : List (Wasm.ValType × Option String)) })
      (funcHeader t xs).body = some ⟨cd, pd⟩ := hd
  simp only [Source.func?, header_gen t xs hh, Option.bind_eq_bind, Option.bind_some, hn, htu,
    hls, List.map_nil, List.append_nil, hOk, dite_true]
  have hx' : listOf (waxFuncHead t ++ xs) = Wasm.Text.L (.atom (.sym "func") ::
      (Source.idSyntax (funcHeader t xs).name ++ (funcHeader t xs).exports ++
        (funcHeader t xs).typeSyntax ++ (funcHeader t xs).locals ++
        (funcHeader t xs).body)) := rfl
  simp only [hd', hx', dite_true, Option.bind, Option.map]
  rfl

theorem inlineImport_gen (I : IdCtx) (t : IntType) (xs : List SExp)
    (hh : ∃ a r, xs = .atom a :: r) :
    Source.inlineImportField? I (listOf (waxFuncHead t ++ xs)) = none := by
  have hh' := header_gen t xs hh
  obtain ⟨a, r, rfl⟩ := hh
  simp only [waxFuncHead, List.cons_append] at hh' ⊢
  simp only [Source.inlineImportField?, toList?_listOf, hh', Option.bind_eq_bind,
    Option.bind_some, funcHeader]
  rfl

theorem field_gen (I : IdCtx) (ts : List (Option String)) (t : IntType) (xs : List SExp)
    (cd : List Instr) (hh : ∃ a r, xs = .atom a :: r)
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (listOf (waxFuncHead t ++ xs))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], cd⟩ :: selfExports ["run"], { funcs := [some "f_0"] }, []) := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp
    (func_plain_gen I ts t xs cd hh hx hT hF hL hOk)
  rw [Source.field?, inlineImport_gen I t xs hh, Option.orElse_none, toList?_listOf]
  rw [show waxFuncHead t ++ xs = .atom (.sym "func") :: ((waxFuncHead t).tail ++ xs) from rfl]
  simp only []
  rw [show (List.cons (.atom (.sym "func")) ((waxFuncHead t).tail ++ xs)) =
    waxFuncHead t ++ xs from rfl, hp]
  simpa using hpv

theorem hint_gen (R : IdCtx) (t : IntType) (xs : List SExp) (hh : ∃ a r, xs = .atom a :: r)
    (hq : ∀ x ∈ xs, Quiet x) :
    Source.fieldHintAt R (listOf (waxFuncHead t ++ xs)) = ({ funcs := [some "f_0"] }, []) := by
  have hh' := header_gen t xs hh
  have hq' := hints_quiet R (xs.foldl (fun n x => n + syntaxNodes x + 1) 1) xs hq
  obtain ⟨a, r, rfl⟩ := hh
  simp only [waxFuncHead, List.cons_append] at hh' ⊢
  simp only [Source.fieldHintAt, toList?_listOf, hh']
  have hi : Source.headed "import" (.atom a) = false := rfl
  simp only [Source.signatureHeader, funcHeader, Source.syntaxTypeHints, hi, hq',
    Bool.false_eq_true, ite_false, Option.isNone_some, List.nil_append]

/-! ## `module?` and `parseSupported?`, for any body behind the interface

The body enters only through three facts: it starts with an atom (`hh`), every token is quiet
(`hq`, no signature hints), and the production cursor reads it as `cd` in the parameters'
context (`hx`). -/

theorem field_eq_gen (t : IntType) (xs : List SExp) (cd : List Instr)
    (hh : ∃ a r, xs = .atom a :: r)
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd) :
    ∃ p, Source.field? (passCtx t) (listOf (waxFuncHead t ++ xs)) =
      some ⟨(oneFuncDecls cd, { funcs := [some "f_0"] }, []), p⟩ := by
  obtain ⟨⟨_, p⟩, h, hv⟩ := Option.map_eq_some_iff.mp
    (field_gen (passCtx t) [] t xs cd hh hx rfl rfl rfl (passCtx_locals_ok t))
  cases hv
  exact ⟨p, h⟩

theorem fields_gen_val (I : IdCtx) (t : IntType) (xs : List SExp) (cd : List Instr)
    (hh : ∃ a r, xs = .atom a :: r)
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd)
    (fs : List SExp) (hI : I = passCtx t) (hfs : fs = oneFuncFields t xs) :
    (Source.mapCertified (Source.field? I) fs).map Subtype.val = some (oneFuncPassOuts t cd) := by
  subst hI hfs
  obtain ⟨p, hp⟩ := field_eq_gen t xs cd hh hx
  exact mapCertified_pair _ _ _ _ _ (by rw [field_type_eq]; rfl) (by rw [hp]; rfl)

theorem provisional_gen (t : IntType) (xs : List SExp) (hh : ∃ a r, xs = .atom a :: r)
    (hq : ∀ x ∈ xs, Quiet x) :
    IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (oneFuncFields t xs).flatMap Source.rawTypeNames }) (oneFuncFields t xs)).map
          Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (oneFuncFields t xs).flatMap Source.rawTypeNames }) (oneFuncFields t xs)).map
          Prod.fst)).typedefs
        ((List.map (Source.fieldHintAt
          { types := (oneFuncFields t xs).flatMap Source.rawTypeNames }) (oneFuncFields t xs)).flatMap
            Prod.snd)) = passCtx t := by
  simp only [oneFuncFields, List.map_cons, List.map_nil, hint_type, hint_gen _ t xs hh hq,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, implicitTypes_nil]
  rfl

theorem refined_gen (t : IntType) (cd : List Instr) :
    IdCtx.concat ((oneFuncPassOuts t cd).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((oneFuncPassOuts t cd).map (·.2.1))).typedefs
        ((oneFuncPassOuts t cd).flatMap (·.2.2))) = passCtx t := rfl

theorem ordered_gen (t : IntType) (cd : List Instr) :
    Source.orderedAfter false ((oneFuncPassOuts t cd).flatMap (·.1)) = true := rfl

theorem startCount_gen (t : IntType) (cd : List Instr) :
    startCount ((oneFuncPassOuts t cd).flatMap (·.1)) ≤ 1 :=
  Nat.le_of_ble_eq_true rfl

theorem moduleFields_gen (t : IntType) (xs : List SExp) :
    (Source.moduleFields? (oneFuncWaxTree t xs)).map Subtype.val = some (oneFuncFields t xs) := by
  simp only [Source.moduleFields?, oneFuncWaxTree, oneFuncFields, toList?_listOf,
    Option.bind_eq_bind, Option.bind_some]
  simp

theorem module_gen (t : IntType) (xs : List SExp) (cd : List Instr)
    (hh : ∃ a r, xs = .atom a :: r) (hq : ∀ x ∈ xs, Quiet x)
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd) :
    (Source.module? (oneFuncWaxTree t xs)).map Subtype.val = some (treeMod t cd) := by
  obtain ⟨⟨_, hf⟩, hm, hv⟩ := Option.map_eq_some_iff.mp (moduleFields_gen t xs)
  cases hv
  simp only [Source.module?, hm, Option.bind_eq_bind, Option.bind_some]
  rw [bind_of_val (fields_gen_val _ t xs cd hh hx _ ?h1 ?f1)]
  case h1 => exact provisional_gen t xs hh hq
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

theorem parseCanonical_gen (p : CanonicalPolicy) (t : IntType) (xs : List SExp) :
    parseCanonicalWith? p (oneFuncWaxTree t xs) = none := by
  unfold parseCanonicalWith? parseModule?
  rw [oneFuncWaxTree, toList?_listOf]
  rfl

theorem parseSupported_gen (t : IntType) (xs : List SExp) (cd : List Instr)
    (hh : ∃ a r, xs = .atom a :: r) (hq : ∀ x ∈ xs, Quiet x)
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd) :
    parseSupported? (oneFuncWaxTree t xs) = some (treeMod t cd) := by
  unfold parseSupported?
  rw [parseCanonical_gen]
  exact module_gen t xs cd hh hq hx

/-! ## Constant trees -/

theorem csrcToks_head {t : IntType} : ∀ c : CTree t, ∃ a r, c.srcToks = .atom a :: r
  | .param k => ⟨_, _, rfl⟩
  | .lit b => ⟨_, _, rfl⟩
  | .bin o a b => by
    obtain ⟨x, r, hr⟩ := csrcToks_head a
    exact ⟨x, r ++ b.srcToks ++ [.atom (.sym (opKeyword t o))], by simp [CTree.srcToks, hr]⟩

/-- A signed decimal spelling differs from any word containing a character that is neither a
digit nor `-`. -/
theorem spelling_ne_word {N : Nat} (b : BitVec N) (w : String) (c : Char) (hc : c ∈ w.toList)
    (hd : c.isDigit = false) (hm : c ≠ '-') : Decompile.Literal.intSpelling b ≠ w := by
  intro h
  rcases (intSpelling_chars b).2 c (h ▸ hc) with h1 | h1
  · rw [hd] at h1; cases h1
  · exact hm h1

theorem spelling_quiet {N : Nat} (b : BitVec N) :
    Quiet (.atom (.sym (Decompile.Literal.intSpelling b))) :=
  .inl ⟨_, rfl, spelling_ne_word b _ 'c' (by decide) rfl (by decide),
    spelling_ne_word b _ 'r' (by decide) rfl (by decide),
    spelling_ne_word b _ 'b' (by decide) rfl (by decide),
    spelling_ne_word b _ 'l' (by decide) rfl (by decide),
    spelling_ne_word b _ 'i' (by decide) rfl (by decide),
    spelling_ne_word b _ 't' (by decide) rfl (by decide)⟩

theorem csrcToks_quiet {t : IntType} : ∀ (c : CTree t), ∀ x ∈ c.srcToks, Quiet x
  | .param k, x, hx => by
    simp only [CTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl ⟨_, rfl, by decide⟩
    · exact .inr ⟨_, rfl⟩
  | .lit b, x, hx => by
    simp only [CTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl ⟨_, rfl, by cases t <;> decide⟩
    · exact spelling_quiet b
  | .bin o a b, x, hx => by
    simp only [CTree.srcToks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with (hx | hx) | rfl
    · exact csrcToks_quiet a x hx
    · exact csrcToks_quiet b x hx
    · exact opKeyword_quiet t o

theorem cfield (I : IdCtx) (ts : List (Option String)) (t : IntType) (c : CTree t)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (listOf (waxFuncHead t ++ c.srcToks))).map Subtype.val =
      some (cfuncDecls t c, { funcs := [some "f_0"] }, []) :=
  field_gen I ts t c.srcToks c.code (csrcToks_head c)
    (fun J hJ => cexpr_srcToks J hJ t c) hT hF hL hOk

theorem chint (R : IdCtx) (t : IntType) (c : CTree t) :
    Source.fieldHintAt R (listOf (waxFuncHead t ++ c.srcToks)) =
      ({ funcs := [some "f_0"] }, []) :=
  hint_gen R t c.srcToks (csrcToks_head c) (csrcToks_quiet c)

/-! ## The `module?` context steps for constant trees -/

theorem cfuncDecl (t : IntType) (c : CTree t) :
    DeclT (passCtx t) (listOf (waxFuncHead t ++ c.srcToks)) (cfuncDecls t c)
      { funcs := [some "f_0"] } [] := by
  obtain ⟨⟨_, p⟩, _, rfl⟩ := Option.map_eq_some_iff.mp
    (cfield (passCtx t) [] t c rfl rfl rfl (passCtx_locals_ok t))
  exact p

theorem cfield_eq (t : IntType) (c : CTree t) :
    Source.field? (passCtx t) (listOf (waxFuncHead t ++ c.srcToks)) =
      some ⟨(cfuncDecls t c, { funcs := [some "f_0"] }, []), cfuncDecl t c⟩ := by
  obtain ⟨⟨_, p⟩, h, rfl⟩ := Option.map_eq_some_iff.mp
    (cfield (passCtx t) [] t c rfl rfl rfl (passCtx_locals_ok t))
  exact h

theorem cfields_val (I : IdCtx) (t : IntType) (c : CTree t) (hI : I = passCtx t) :
    (Source.mapCertified (Source.field? I) (ctreeFields t c)).map Subtype.val =
      some (cpassOuts t c) := by
  subst hI
  exact mapCertified_pair _ _ _ _ _ (by rw [field_type_eq]; rfl) (by rw [cfield_eq]; rfl)

theorem cprovisional_eq (t : IntType) (c : CTree t) :
    IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (ctreeFields t c).flatMap Source.rawTypeNames }) (ctreeFields t c)).map
          Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (ctreeFields t c).flatMap Source.rawTypeNames }) (ctreeFields t c)).map
          Prod.fst)).typedefs
        ((List.map (Source.fieldHintAt
          { types := (ctreeFields t c).flatMap Source.rawTypeNames }) (ctreeFields t c)).flatMap
            Prod.snd)) = passCtx t := by
  simp only [ctreeFields, List.map_cons, List.map_nil, hint_type, chint, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, implicitTypes_nil]
  rfl

theorem crefined_eq (t : IntType) (c : CTree t) :
    IdCtx.concat ((cpassOuts t c).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((cpassOuts t c).map (·.2.1))).typedefs
        ((cpassOuts t c).flatMap (·.2.2))) = passCtx t := rfl

theorem cmodule (t : IntType) (c : CTree t) :
    (Source.module? (ctreeWaxTree t c)).map Subtype.val = some (treeMod t c.code) :=
  module_gen t c.srcToks c.code (csrcToks_head c) (csrcToks_quiet c)
    (fun J hJ => cexpr_srcToks J hJ t c)

theorem cparseCanonical (p : CanonicalPolicy) (t : IntType) (c : CTree t) :
    parseCanonicalWith? p (ctreeWaxTree t c) = none :=
  parseCanonical_gen p t c.srcToks

theorem cparseSupported (t : IntType) (c : CTree t) :
    parseSupported? (ctreeWaxTree t c) = some (treeMod t c.code) :=
  parseSupported_gen t c.srcToks c.code (csrcToks_head c) (csrcToks_quiet c)
    (fun J hJ => cexpr_srcToks J hJ t c)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField
