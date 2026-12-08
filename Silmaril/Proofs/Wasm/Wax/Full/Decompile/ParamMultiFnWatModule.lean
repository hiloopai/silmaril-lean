module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Defs
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatModule
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesField
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatModule
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxModule
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxContext

@[expose] public section

/-! # Proofs: production `module?` on the multi-function document with declared locals

`KTreesWatModule`'s module step, restated for #9867's `MFn` functions. Each function field
carries its declared locals `(local $x_k T)` and any body behind the `MBody` interface. The field
step follows `BodyWat` (declared locals) and `KTreesField` (the `$f_i` / `$t_k` head and any
export name).

* The field: `mFuncHeader`, `header_m`, `locals_m`, `typeUse_m`, `func_m`, `inlineImport_m`,
  `field_m`, `hint_m`.
* Contexts: `concat_mCtx`, `mCtx_locals_ok`.
* The module: `fields_m`, `provisional_m`, `refined_m`, `ordered_m`, `startCount_m`,
  `resolve_m`, `build_m`, `parseCanonical_m`, then `module_multiDoc` and
  `parseSupported_multiDoc`.

There is no bound on the number of functions here. The `u32` bounds on call targets and on the
local space are in `MBody` (`read`, `bounded`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatModule

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Text (Distinct)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesField
  (list_listOf index_tyNum)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule
  (append_implicit_nil kTypeCtx_i32 kTypeCtx_i64 distinct_kFuncNames kCtx_ok hint_kType
    field_kType functionType_kCtx mapCertified_cons mapCertified_map orderedAfter_of_noImport)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatModule
  (dNames headed_local local_d flat_singletons dNames_two_add distinct_dNames localName_zero
    localName_one)

/-! ## The function field -/

/-- Every element of a flat body's atoms is an atom. -/
theorem flatAtoms_atoms (W : Target.TInstr → List String) (is : List Target.TInstr) :
    ∀ x ∈ flatAtoms W is, ∃ a, x = .atom a := by
  intro x hx
  simp only [flatAtoms, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨_, _, w, _, rfl⟩ := hx
  exact ⟨_, rfl⟩

/-- Function `i`'s header. -/
def mFuncHeader (i : Nat) (f : MFn) (name : String) : Source.Header :=
  ⟨some (Convert.funcName i),
    [listOf [.atom (.sym "export"), .atom (.str name.toUTF8.data.toList)]],
    some (listOf [.atom (.sym "type"), .atom (.id (Convert.typeName (tyNum f.t)))]),
    [listOf [.atom (.sym "param"), .atom (.id (Convert.localName 0)), .atom (.sym (typeWord f.t))],
      listOf [.atom (.sym "param"), .atom (.id (Convert.localName 1)),
        .atom (.sym (typeWord f.t))]],
    [listOf [.atom (.sym "result"), .atom (.sym (typeWord f.t))]], mLocalTrees f,
    flatAtoms mWords f.body⟩

/-- Function `i`'s declarations: the function, then its export. -/
def mFnDecls (f : MFn) (C : List Wasm.Instr) (name : String) : List Decl :=
  .func (mfnFunc f C) :: selfExports [name]

theorem mFnTree_eq (i : Nat) (f : MFn) (name : String) :
    mFnTree i f name = listOf (mFnHead i f name ++ mLocalTrees f ++ flatAtoms mWords f.body) :=
  rfl

/-- Before the locals, a keyword other than `local` heads nothing in `locals ++ body`. -/
theorem takeWhile_LB (f : MFn) (kw : String) (hkw : kw ≠ "local") :
    (mLocalTrees f ++ flatAtoms mWords f.body).takeWhile (Source.headed kw) = [] := by
  cases hL : mLocalTrees f with
  | cons x xs =>
    have : x ∈ mLocalTrees f := by rw [hL]; simp
    simp only [mLocalTrees, List.mem_map] at this
    obtain ⟨j, -, rfl⟩ := this
    simp [headed_local, Ne.symm hkw]
  | nil =>
    simp only [List.nil_append]
    cases hB : flatAtoms mWords f.body with
    | nil => rfl
    | cons y ys =>
      obtain ⟨a, rfl⟩ := flatAtoms_atoms mWords f.body y (by rw [hB]; simp)
      simp [Source.headed, toList?]

theorem takeWhile_local (f : MFn) :
    (mLocalTrees f ++ flatAtoms mWords f.body).takeWhile (Source.headed "local") =
      mLocalTrees f := by
  rw [List.takeWhile_append_of_pos (fun x hx => by
    simp only [mLocalTrees, List.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    simp [headed_local])]
  cases hB : flatAtoms mWords f.body with
  | nil => simp
  | cons y ys =>
    obtain ⟨a, rfl⟩ := flatAtoms_atoms mWords f.body y (by rw [hB]; simp)
    simp [Source.headed, toList?]

theorem header_m (i : Nat) (f : MFn) (name : String) :
    Source.header? "func" (mFnTree i f name) = some (mFuncHeader i f name) := by
  rw [mFnTree_eq, Source.header?, toList?_listOf]
  have h1 := takeWhile_LB f "result" (by decide)
  have h2 := takeWhile_local f
  simp [-listOf_cons, mFnHead, Source.stripId, Source.headed, toList?_listOf, h1, h2,
    mFuncHeader]
  rw [show 3 + (mLocalTrees f).length = (mLocalTrees f).length + 1 + 1 + 1 by omega]
  simp

theorem localsOut_length (f : MFn) (hb : 2 + f.nl < 2 ^ 32) :
    (((List.range f.nl).map fun j => [((.num (.int f.t) : Wasm.ValType),
      some (Convert.localName (2 + j)))]).flatten).length < 2 ^ 32 := by
  rw [flat_singletons (fun j => ((.num (.int f.t) : Wasm.ValType),
    some (Convert.localName (2 + j))))]
  simp; omega

theorem locals_m (I : IdCtx) (f : MFn) (hb : 2 + f.nl < 2 ^ 32) :
    (Source.concat? (Source.local? I) (mLocalTrees f)).map Subtype.val =
      some ((List.range f.nl).map fun j => ((.num (.int f.t) : Wasm.ValType),
        some (Convert.localName (2 + j)))) := by
  have hm := mapCertified_map (Source.local? I) (fun j => dLocalTree f.t (2 + j))
    (fun j => [((.num (.int f.t) : Wasm.ValType), some (Convert.localName (2 + j)))])
    (List.range f.nl)
    (fun j _ => local_d I f.t (2 + j))
  obtain ⟨⟨_, pa⟩, ha, hv⟩ := Option.map_eq_some_iff.mp hm
  change _ = _ at hv
  subst hv
  have hl := localsOut_length f hb
  simp only [Source.concat?, mLocalTrees, ha, Option.bind_eq_bind, Option.bind_some, hl,
    dite_true, Option.map_some]
  rw [flat_singletons]

theorem params_m (I : IdCtx) (i : Nat) (f : MFn) (name : String) :
    (Source.concat? (Source.param? I) (mFuncHeader i f name).params).map Subtype.val =
      some [(.num (.int f.t), some "x_0"), (.num (.int f.t), some "x_1")] := by
  simp only [mFuncHeader]
  rw [localName_zero, localName_one]
  cases f.t <;> rfl

theorem results_m (I : IdCtx) (i : Nat) (f : MFn) (name : String) :
    (Source.concat? (Source.result? I) (mFuncHeader i f name).results).map Subtype.val =
      some [.num (.int f.t)] := by
  obtain ⟨t, nl, body⟩ := f
  cases t <;> rfl

/-- **The numeric type use** `(type $t_k)` with the two named parameters and the result. -/
theorem typeUse_m (I : IdCtx) (ts : List (Option String)) (i : Nat) (f : MFn) (name : String)
    (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hF : functionType? I (tyIdx f.t) =
      some ⟨[.num (.int f.t), .num (.int f.t)], [.num (.int f.t)]⟩) :
    (Source.typeUse? I (mFuncHeader i f name)).map
        (fun tu => (tu.index, tu.parameters, tu.uses)) =
      some ((tyIdx f.t), [some "x_0", some "x_1"], []) := by
  obtain ⟨⟨_, ps⟩, hps, rfl⟩ := Option.map_eq_some_iff.mp (params_m I i f name)
  obtain ⟨⟨_, rs⟩, hrs, rfl⟩ := Option.map_eq_some_iff.mp (results_m I i f name)
  have hi0 : (Source.index? (k := .type_) I.types
      (.atom (.id (Convert.typeName (tyNum f.t))))).map Subtype.val = some (tyIdx f.t) := by
    rw [hT]; exact index_tyNum f.t ts
  obtain ⟨⟨_, pi⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp hi0
  have hok : ({ locals := [some "x_0", some "x_1"] } : IdCtx).Ok := by decide
  simp only [Source.typeUse?]
  simp only [hps, hrs]
  simp only [mFuncHeader]
  simp only [list_listOf]
  simp [hi, hF, hok, Source.ensure]

/-- **The plain function field.** `Source.func?` reads function `i`'s field as its
declarations. Source checks: the type names and type `tyNum f.t` of `I` (`hT`, `hF`), no
enclosing locals (`hL`), the function names `kFuncNames n` (`hFn`), and the body context well
formed (`hOk`). The body read is `MBody.read`. -/
theorem func_m (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : MFn) (name : String)
    (C : List Wasm.Instr) (hb : MBody n f C)
    (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hF : functionType? I (tyIdx f.t) =
      some ⟨[.num (.int f.t), .num (.int f.t)], [.num (.int f.t)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n)
    (hOk : (I ++ { locals := localNames (2 + f.nl) }).Ok) :
    (Source.func? I (mFnTree i f name)).map Subtype.val =
      some (mFnDecls f C name, { funcs := [some (Convert.funcName i)] }, []) := by
  obtain ⟨⟨_, pn⟩, hnm, hnv⟩ := Option.map_eq_some_iff.mp (exports_k name)
  change _ = [name] at hnv
  subst hnv
  obtain ⟨⟨ti, tp, tus, tsd⟩, htu, htuv⟩ :=
    Option.map_eq_some_iff.mp (typeUse_m I ts i f name hT hF)
  simp only [Prod.mk.injEq] at htuv
  obtain ⟨rfl, rfl, rfl⟩ := htuv
  obtain ⟨⟨_, pl⟩, hls, hlv⟩ := Option.map_eq_some_iff.mp (locals_m I f hb.bounded)
  change _ = (List.range f.nl).map (fun j => ((.num (.int f.t) : Wasm.ValType),
    some (Convert.localName (2 + j)))) at hlv
  subst hlv
  have hctx : [some "x_0", some "x_1"] ++ ((List.range f.nl).map (fun j =>
      ((.num (.int f.t) : Wasm.ValType), some (Convert.localName (2 + j))))).map Prod.snd =
      dNames (2 + f.nl) := by
    rw [dNames_two_add]; simp [Function.comp_def]
  have hJL : (I ++ { locals := [some "x_0", some "x_1"] ++ ((List.range f.nl).map (fun j =>
      ((.num (.int f.t) : Wasm.ValType), some (Convert.localName (2 + j))))).map Prod.snd }).locals
      = localNames (2 + f.nl) := by
    change I.locals ++ _ = _
    rw [hL, hctx]; rfl
  have hJF : (I ++ { locals := [some "x_0", some "x_1"] ++ ((List.range f.nl).map (fun j =>
      ((.num (.int f.t) : Wasm.ValType), some (Convert.localName (2 + j))))).map Prod.snd }).funcs
      = kFuncNames n := by
    change I.funcs ++ [] = _
    rw [hFn, List.append_nil]
  have hOk' : (I ++ { locals := [some "x_0", some "x_1"] ++ ((List.range f.nl).map (fun j =>
      ((.num (.int f.t) : Wasm.ValType),
        some (Convert.localName (2 + j))))).map Prod.snd }).Ok := by
    rw [hctx]; exact hOk
  obtain ⟨⟨v, pd⟩, hd, hv⟩ := Option.map_eq_some_iff.mp (hb.read _ hJL hJF)
  change v = C at hv
  subst v
  have hd' : Source.expr?
      (I ++ { locals := [some "x_0", some "x_1"] ++ ((List.range f.nl).map (fun j =>
        ((.num (.int f.t) : Wasm.ValType), some (Convert.localName (2 + j))))).map Prod.snd })
      (mFuncHeader i f name).body = some ⟨C, pd⟩ := hd
  have hnm' : Source.exports? (mFuncHeader i f name).exports = some ⟨[name], pn⟩ := hnm
  have hls' : Source.concat? (Source.local? I) (mFuncHeader i f name).locals = some ⟨_, pl⟩ :=
    hls
  have hx : mFnTree i f name = Wasm.Text.L (.atom (.sym "func") ::
      (Source.idSyntax (mFuncHeader i f name).name ++ (mFuncHeader i f name).exports ++
        (mFuncHeader i f name).typeSyntax ++ (mFuncHeader i f name).locals ++
        (mFuncHeader i f name).body)) := by
    rw [mFnTree_eq]; rfl
  have hmap : ((List.range f.nl).map (fun j => ((.num (.int f.t) : Wasm.ValType),
      some (Convert.localName (2 + j))))).map Prod.fst = List.replicate f.nl (.num (.int f.t)) := by
    simp [Function.comp_def]
  simp only [Source.func?, header_m, Option.bind_eq_bind, Option.bind_some, hnm', htu, hls',
    hOk', dite_true]
  simp only [hd', hx, dite_true, Option.bind, Option.map]
  simp [mFnDecls, mfnFunc, hmap, mFuncHeader]

theorem inlineImport_m (I : IdCtx) (i : Nat) (f : MFn) (name : String) :
    Source.inlineImportField? I (mFnTree i f name) = none := by
  obtain ⟨⟨_, pn⟩, hnm, hnv⟩ := Option.map_eq_some_iff.mp (exports_k name)
  change _ = [name] at hnv
  subst hnv
  have hh := header_m i f name
  have hnm' : Source.exports? (mFuncHeader i f name).exports = some ⟨[name], pn⟩ := hnm
  rw [mFnTree_eq] at hh ⊢
  simp only [mFnHead, List.cons_append, List.nil_append] at hh ⊢
  simp only [Source.inlineImportField?, toList?_listOf, Option.bind_eq_bind, Option.bind_some,
    hh, hnm']
  simp only [mFuncHeader]
  cases hB : flatAtoms mWords f.body with
  | nil => rfl
  | cons y ys =>
    obtain ⟨a, rfl⟩ := flatAtoms_atoms mWords f.body y (by rw [hB]; simp)
    rfl

/-- **The production dispatch.** `Source.field?` tries `inlineImportField?` (which fails), then
reads the field with the plain `func?`. -/
theorem field_m (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : MFn) (name : String)
    (C : List Wasm.Instr) (hb : MBody n f C)
    (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hF : functionType? I (tyIdx f.t) =
      some ⟨[.num (.int f.t), .num (.int f.t)], [.num (.int f.t)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n)
    (hOk : (I ++ { locals := localNames (2 + f.nl) }).Ok) :
    (Source.field? I (mFnTree i f name)).map Subtype.val =
      some (mFnDecls f C name, { funcs := [some (Convert.funcName i)] }, []) := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp (func_m I ts n i f name C hb hT hF hL hFn hOk)
  rw [Source.field?, inlineImport_m, Option.orElse_none, mFnTree_eq, toList?_listOf]
  rw [show mFnHead i f name ++ mLocalTrees f ++ flatAtoms mWords f.body =
    .atom (.sym "func") :: ((mFnHead i f name).tail ++ mLocalTrees f ++ flatAtoms mWords f.body)
    by simp [mFnHead]]
  simp only []
  rw [show (List.cons (.atom (.sym "func"))
      ((mFnHead i f name).tail ++ mLocalTrees f ++ flatAtoms mWords f.body)) =
    mFnHead i f name ++ mLocalTrees f ++ flatAtoms mWords f.body by simp [mFnHead],
    ← mFnTree_eq, hp]
  simpa using hpv

/-- **The hint pass** names function `i` and contributes no implicit types. -/
theorem hint_m (R : IdCtx) (i : Nat) (f : MFn) (name : String)
    (hq : Source.syntaxTypeHints R (flatAtoms mWords f.body) = []) :
    Source.fieldHintAt R (mFnTree i f name) = ({ funcs := [some (Convert.funcName i)] }, []) := by
  have hh := header_m i f name
  rw [Source.fieldHintAt]
  rw [show toList? (mFnTree i f name) =
      some (mFnHead i f name ++ mLocalTrees f ++ flatAtoms mWords f.body) by
    rw [mFnTree_eq, toList?_listOf]]
  simp only [mFnHead, List.cons_append]
  rw [hh]
  cases hB : flatAtoms mWords f.body with
  | nil => simp [Source.signatureHeader, mFuncHeader, hB, Source.syntaxTypeHints,
      Source.syntaxTypeHintsFuel]
  | cons y ys =>
    obtain ⟨a, rfl⟩ := flatAtoms_atoms mWords f.body y (by rw [hB]; simp)
    have hi : Source.headed "import" (.atom a) = false := rfl
    rw [hB] at hq
    simp only [Source.signatureHeader, mFuncHeader, hB, hi, Bool.false_eq_true, ite_false]
    simp [hq]

/-! ## Contexts -/

theorem concat_fnCtx_m (k : Nat) : ∀ fs : List (String × MFn),
    IdCtx.concat ((fs.zipIdx k).map fun (_, i) => kFnCtx i) =
      { funcs := (List.range' k fs.length).map fun j => some (Convert.funcName j) }
  | [] => rfl
  | p :: fs => by
    rw [List.zipIdx_cons, List.map_cons]
    change kFnCtx k ++ IdCtx.concat _ = _
    rw [concat_fnCtx_m (k + 1) fs]
    rfl

/-- **Context assembly.** The type fields' and the function fields' contexts concatenate to
`kCtx n`. -/
theorem concat_mCtx (fs : List (String × MFn)) :
    IdCtx.concat (kTypeCtx .i32 :: kTypeCtx .i64 :: fs.zipIdx.map fun (_, i) => kFnCtx i) =
      kCtx fs.length := by
  change kTypeCtx .i32 ++ (kTypeCtx .i64 ++ IdCtx.concat _) = _
  rw [concat_fnCtx_m 0 fs, kTypeCtx_i32, kTypeCtx_i64, kCtx, kFuncNames, List.range_eq_range']
  rfl

/-- The body context of a function with `nl` declared locals is well formed. -/
theorem mCtx_locals_ok (n nl : Nat) : (kCtx n ++ { locals := localNames (2 + nl) }).Ok := by
  have e : kCtx n ++ { locals := localNames (2 + nl) } =
      { types := [some "t_0", some "t_1"], fields := [[], []],
        typedefs := [some (funcRec (treeFT .i32), 0), some (funcRec (treeFT .i64), 0)],
        funcs := kFuncNames n ++ [], locals := [] ++ dNames (2 + nl) } := rfl
  rw [e, List.append_nil, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact distinct_kFuncNames n
    | exact distinct_dNames _
    | simp [Distinct]

/-! ## The fields -/

/-- The document's fields: both type fields, then every function field in index order. -/
def mFields (fs : List (String × MFn)) : List SExp :=
  kTypeTree .i32 :: kTypeTree .i64 :: fs.zipIdx.map fun (p, i) => mFnTree i p.2 p.1

/-- What `field?` returns for every field of the document. -/
def mOuts (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) :
    List (List Decl × IdCtx × List Wasm.FuncType) :=
  ([.type (funcRec (treeFT .i32))], kTypeCtx .i32, []) ::
    ([.type (funcRec (treeFT .i64))], kTypeCtx .i64, []) ::
      fs.zipIdx.map fun (p, i) => (mFnDecls p.2 (C p.2) p.1, kFnCtx i, [])

theorem moduleFields_m (fs : List (String × MFn)) :
    (Source.moduleFields? (multiDoc fs)).map Subtype.val = some (mFields fs) := by
  simp only [Source.moduleFields?, multiDoc, mFields, doc, toList?_listOf,
    Option.bind_eq_bind, Option.bind_some]
  simp

/-- **Both `field?` passes** in `kCtx n`. -/
theorem fields_m (fs : List (String × MFn)) (C : MFn → List Wasm.Instr)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) :
    (Source.mapCertified (Source.field? (kCtx fs.length)) (mFields fs)).map Subtype.val =
      some (mOuts fs C) := by
  refine mapCertified_cons _ _ _ _ _ (field_kType _ .i32)
    (mapCertified_cons _ _ _ _ _ (field_kType _ .i64) ?_)
  apply mapCertified_map
  rintro ⟨p, i⟩ hpi
  exact field_m (kCtx fs.length) [] fs.length i p.2 p.1 (C p.2)
    (hb p (List.fst_mem_of_mem_zipIdx hpi)) rfl (functionType_kCtx _ _) rfl rfl
    (mCtx_locals_ok _ _)

theorem hints_m (R : IdCtx) (fs : List (String × MFn))
    (hq : ∀ p ∈ fs, Source.syntaxTypeHints R (flatAtoms mWords p.2.body) = []) :
    (mFields fs).map (Source.fieldHintAt R) =
      (kTypeCtx .i32, []) :: (kTypeCtx .i64, []) ::
        fs.zipIdx.map fun (_, i) => (kFnCtx i, ([] : List Wasm.FuncType)) := by
  rw [mFields, List.map_cons, List.map_cons, hint_kType, hint_kType, List.map_map]
  congr 2
  apply List.map_congr_left
  rintro ⟨p, i⟩ hpi
  exact hint_m R i p.2 p.1 (hq p (List.fst_mem_of_mem_zipIdx hpi))

theorem ctxs_m (fs : List (String × MFn)) :
    ((kTypeCtx .i32, ([] : List Wasm.FuncType)) :: (kTypeCtx .i64, []) ::
        fs.zipIdx.map fun (_, i) => (kFnCtx i, ([] : List Wasm.FuncType))).map Prod.fst =
      kTypeCtx .i32 :: kTypeCtx .i64 :: fs.zipIdx.map fun (_, i) => kFnCtx i := by
  simp only [List.map_cons, List.map_map]
  congr 2

theorem uses_m (fs : List (String × MFn)) :
    ((kTypeCtx .i32, ([] : List Wasm.FuncType)) :: (kTypeCtx .i64, []) ::
        fs.zipIdx.map fun (_, i) => (kFnCtx i, ([] : List Wasm.FuncType))).flatMap Prod.snd =
      [] := by
  simp only [List.flatMap_cons, List.nil_append, List.flatMap_eq_nil_iff, List.mem_map]
  rintro _ ⟨⟨p, i⟩, _, rfl⟩
  rfl

theorem outCtxs_m (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) :
    (mOuts fs C).map (·.2.1) =
      kTypeCtx .i32 :: kTypeCtx .i64 :: fs.zipIdx.map fun (_, i) => kFnCtx i := by
  simp only [mOuts, List.map_cons, List.map_map]
  congr 2

theorem outUses_m (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) :
    (mOuts fs C).flatMap (·.2.2) = [] := by
  simp only [mOuts, List.flatMap_cons, List.nil_append, List.flatMap_eq_nil_iff, List.mem_map]
  rintro _ ⟨⟨p, i⟩, _, rfl⟩
  rfl

/-- **Provisional context**: the hint pass assembles `kCtx n`, with no implicit types. -/
theorem provisional_m (fs : List (String × MFn)) (R : IdCtx)
    (hq : ∀ p ∈ fs, Source.syntaxTypeHints R (flatAtoms mWords p.2.body) = []) :
    IdCtx.concat (((mFields fs).map (Source.fieldHintAt R)).map Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat (((mFields fs).map
        (Source.fieldHintAt R)).map Prod.fst)).typedefs
        (((mFields fs).map (Source.fieldHintAt R)).flatMap Prod.snd)) = kCtx fs.length := by
  rw [hints_m R fs hq, ctxs_m, uses_m, concat_mCtx]
  exact append_implicit_nil _

/-- **Refined context**: the first pass's results assemble `kCtx n` again. -/
theorem refined_m (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) :
    IdCtx.concat ((mOuts fs C).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((mOuts fs C).map (·.2.1))).typedefs
        ((mOuts fs C).flatMap (·.2.2))) = kCtx fs.length := by
  rw [outCtxs_m, outUses_m, concat_mCtx]
  exact append_implicit_nil _

/-! ## Declarations: ordering, start, `resolve` and `build` -/

/-- The declarations of the function fields from index `k`. -/
def mFnDeclsFrom (k : Nat) (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) : List Decl :=
  (fs.zipIdx k).flatMap fun (p, _) => mFnDecls p.2 (C p.2) p.1

theorem decls_m (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) :
    (mOuts fs C).flatMap (·.1) =
      .type (funcRec (treeFT .i32)) :: .type (funcRec (treeFT .i64)) :: mFnDeclsFrom 0 fs C := by
  simp only [mOuts, List.flatMap_cons, mFnDeclsFrom, List.flatMap_map]
  rfl

theorem mem_mFnDeclsFrom {k : Nat} {fs : List (String × MFn)} {C : MFn → List Wasm.Instr}
    {d : Decl} (h : d ∈ mFnDeclsFrom k fs C) :
    (∃ fn, d = .func fn) ∨ ∃ nm, d = .exportSelf nm := by
  simp only [mFnDeclsFrom, List.mem_flatMap] at h
  obtain ⟨⟨p, i⟩, _, hd⟩ := h
  simp only [mFnDecls, selfExports, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

/-- **Ordering**: there are no imports, so no import follows a definition. -/
theorem ordered_m (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) :
    Source.orderedAfter false ((mOuts fs C).flatMap (·.1)) = true := by
  rw [decls_m]
  apply orderedAfter_of_noImport
  intro d hd
  simp only [List.mem_cons] at hd
  rcases hd with rfl | rfl | hd
  · rfl
  · rfl
  · rcases mem_mFnDeclsFrom hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- **Start**: there is no start declaration. -/
theorem startCount_m (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) :
    startCount ((mOuts fs C).flatMap (·.1)) ≤ 1 := by
  unfold startCount
  rw [List.length_eq_zero_iff.mpr ?h]
  · exact Nat.zero_le 1
  case h =>
    rw [decls_m, List.filter_eq_nil_iff]
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · simp
    · simp
    · rcases mem_mFnDeclsFrom hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- The resolved function declarations from index `k`. -/
def mResolvedFrom (k : Nat) (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) :
    List Decl :=
  (fs.zipIdx k).flatMap fun (p, i) =>
    [.func (mfnFunc p.2 (C p.2)), .export_ ⟨p.1, .func (mkIdx i)⟩]

theorem resolveAux_m (C : MFn → List Wasm.Instr) (k : Nat) :
    ∀ (fs : List (String × MFn)) (count : Space → Nat) (last : Option (Space × Nat)),
      count .func = k → resolveAux count last (mFnDeclsFrom k fs C) = mResolvedFrom k fs C
  | [], _, _, _ => rfl
  | p :: fs, count, last, hk => by
    have e1 : mFnDeclsFrom k (p :: fs) C =
        .func (mfnFunc p.2 (C p.2)) :: .exportSelf p.1 :: mFnDeclsFrom (k + 1) fs C := rfl
    have e2 : mResolvedFrom k (p :: fs) C =
        .func (mfnFunc p.2 (C p.2)) :: .export_ ⟨p.1, .func (mkIdx k)⟩ ::
          mResolvedFrom (k + 1) fs C := rfl
    rw [e1, e2]
    let count' : Space → Nat := fun s => if s = .func then count s + 1 else count s
    have e3 : resolveAux count last
        (.func (mfnFunc p.2 (C p.2)) :: .exportSelf p.1 :: mFnDeclsFrom (k + 1) fs C) =
        .func (mfnFunc p.2 (C p.2)) :: ([.export_ ⟨p.1, externIdxOf .func (count .func)⟩] ++
          resolveAux count' (some (.func, count .func)) (mFnDeclsFrom (k + 1) fs C)) := rfl
    rw [e3, resolveAux_m C (k + 1) fs count' _ (by simp [count', hk]), hk]
    rfl

theorem resolve_m (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) :
    resolve ((mOuts fs C).flatMap (·.1)) =
      .type (funcRec (treeFT .i32)) :: .type (funcRec (treeFT .i64)) :: mResolvedFrom 0 fs C := by
  rw [decls_m]
  exact congrArg
    (fun r => Decl.type (funcRec (treeFT .i32)) :: Decl.type (funcRec (treeFT .i64)) :: r)
    (resolveAux_m C 0 fs (fun _ => 0) none rfl)

theorem filterMap_mResolved_nil {X : Type} (C : MFn → List Wasm.Instr) (h : Decl → Option X)
    (hf : ∀ fn, h (.func fn) = none) (he : ∀ e, h (.export_ e) = none) (k : Nat) :
    ∀ fs : List (String × MFn), (mResolvedFrom k fs C).filterMap h = []
  | [] => rfl
  | p :: fs => by
    have e : mResolvedFrom k (p :: fs) C =
        .func (mfnFunc p.2 (C p.2)) :: .export_ ⟨p.1, .func (mkIdx k)⟩ ::
          mResolvedFrom (k + 1) fs C := rfl
    rw [e, List.filterMap_cons, hf, List.filterMap_cons, he]
    exact filterMap_mResolved_nil C h hf he (k + 1) fs

theorem filterMap_mResolved_funcs (C : MFn → List Wasm.Instr) (h : Decl → Option Wasm.Func)
    (hf : ∀ fn, h (.func fn) = some fn) (he : ∀ e, h (.export_ e) = none) (k : Nat) :
    ∀ fs : List (String × MFn),
      (mResolvedFrom k fs C).filterMap h = fs.map fun p => mfnFunc p.2 (C p.2)
  | [] => rfl
  | p :: fs => by
    have e : mResolvedFrom k (p :: fs) C =
        .func (mfnFunc p.2 (C p.2)) :: .export_ ⟨p.1, .func (mkIdx k)⟩ ::
          mResolvedFrom (k + 1) fs C := rfl
    rw [e, List.filterMap_cons, hf, List.filterMap_cons, he,
      filterMap_mResolved_funcs C h hf he (k + 1) fs]
    rfl

theorem filterMap_mResolved_exports (C : MFn → List Wasm.Instr) (h : Decl → Option Wasm.Export)
    (hf : ∀ fn, h (.func fn) = none) (he : ∀ e, h (.export_ e) = some e) (k : Nat) :
    ∀ fs : List (String × MFn), (mResolvedFrom k fs C).filterMap h =
      (fs.zipIdx k).map fun (p, i) => ⟨p.1, .func (fidx i)⟩
  | [] => rfl
  | p :: fs => by
    have e : mResolvedFrom k (p :: fs) C =
        .func (mfnFunc p.2 (C p.2)) :: .export_ ⟨p.1, .func (mkIdx k)⟩ ::
          mResolvedFrom (k + 1) fs C := rfl
    rw [e, List.filterMap_cons, hf, List.filterMap_cons, he,
      filterMap_mResolved_exports C h hf he (k + 1) fs]
    rfl

theorem build_m (fs : List (String × MFn)) (C : MFn → List Wasm.Instr) :
    build (.type (funcRec (treeFT .i32)) :: .type (funcRec (treeFT .i64)) ::
      mResolvedFrom 0 fs C) [] = multiMod fs C := by
  unfold build multiMod
  simp only [List.filterMap_cons]
  rw [filterMap_mResolved_funcs C _ (fun _ => rfl) (fun _ => rfl),
    filterMap_mResolved_exports C _ (fun _ => rfl) (fun _ => rfl)]
  repeat rw [filterMap_mResolved_nil C _ (fun _ => rfl) (fun _ => rfl)]
  rfl

/-! ## `module?` and `parseSupported?` -/

open OpTreeWaxModule in
theorem fields_of_eq_m (fs : List (String × MFn)) (C : MFn → List Wasm.Instr)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) (I : IdCtx) (xs : List SExp)
    (hI : I = kCtx fs.length) (hxs : xs = mFields fs) :
    (Source.mapCertified (Source.field? I) xs).map Subtype.val = some (mOuts fs C) := by
  subst hI hxs
  exact fields_m fs C hb

open OpTreeWaxModule in
/-- **`module?`** reads the multi-function document as exactly `multiMod fs C`. -/
theorem module_multiDoc (fs : List (String × MFn)) (C : MFn → List Wasm.Instr)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) :
    (Source.module? (multiDoc fs)).map Subtype.val = some (multiMod fs C) := by
  obtain ⟨⟨_, hf⟩, hm, hv⟩ := Option.map_eq_some_iff.mp (moduleFields_m fs)
  cases hv
  simp only [Source.module?, hm, Option.bind_eq_bind, Option.bind_some]
  rw [bind_of_val (fields_of_eq_m fs C hb _ _ ?h1 ?f1)]
  case h1 => exact provisional_m fs _ fun p hp => (hb p hp).hints _
  case f1 => rfl
  rw [bind_of_val (fields_of_eq_m fs C hb _ _ ?h2 ?f2)]
  case h2 => exact refined_m fs C
  case f2 => rfl
  split
  · split
    · split
      · split
        · simp only [Option.map_some, resolve_m, outUses_m]
          exact congrArg some (build_m fs C)
        · exact absurd (startCount_m fs C) ‹_›
      · exact absurd (ordered_m fs C) ‹_›
    · exact absurd (refined_m fs C ▸ kCtx_ok fs.length) ‹_›
  · exact absurd rfl ‹_›

/-- The canonical parser rejects the document: it needs exactly one top-level `(module …)`. -/
theorem parseCanonical_m (p : CanonicalPolicy) (fs : List (String × MFn)) :
    parseCanonicalWith? p (multiDoc fs) = none := by
  unfold parseCanonicalWith? parseModule?
  rw [multiDoc, doc, toList?_listOf]
  rfl

/-- **`parseSupported?`**: the canonical path rejects the document; `module?` reads it. -/
theorem parseSupported_multiDoc (fs : List (String × MFn)) (C : MFn → List Wasm.Instr)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) :
    parseSupported? (multiDoc fs) = some (multiMod fs C) := by
  unfold parseSupported?
  rw [parseCanonical_m]
  exact module_multiDoc fs C hb

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatModule
