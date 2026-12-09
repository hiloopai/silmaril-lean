module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesField.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxModule

@[expose] public section

/-! # Proofs: production `module?` on the KTree document

* Contexts: `append_implicit_nil`, `concat_fnCtx`, `concat_kCtx`, `distinct_kFuncNames`,
  `kCtx_ok`, `kCtx_locals_ok`.
* Field families: `fieldsOf`, `docOf`, `FieldFamily` (what the module step needs of a family
  of function fields), `family_kFnTree`.
* Fields: `moduleFields_gen`, `moduleFields_ktreesDoc`, `rawTypeNames_kType`,
  `rawTypeNames_kFn`, `hint_kType`, `field_kType`, `functionType_kCtx`, `fields_gen`,
  `fields_kCtx` (with `mapCertified_cons`, `mapCertified_map`), `hints_gen`, `hints_k`,
  `provisional_gen`, `provisional_k`, `refined_k`.
* Declarations: `decls_k`, `ordered_k`, `startCount_k`, `resolveAux_k`, `resolve_k`, `build_k`.
* Composition: `module_gen`, `module_k`, `parseCanonical_gen`, `parseCanonical_k`,
  `parseSupported_gen`, `parseSupported_k`, `textCore_k`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Text (Distinct)

private theorem typeName_zero : Convert.typeName 0 = "t_0" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

private theorem typeName_one : Convert.typeName 1 = "t_1" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

/-! ## Contexts -/

theorem append_implicit_nil (I : IdCtx) : I ++ implicitCtx [] = I := by
  show IdCtx.append I _ = I
  cases I
  simp [IdCtx.append, implicitCtx]

theorem concat_fnCtx (k : Nat) : ∀ fs : List (String × KFn),
    IdCtx.concat ((fs.zipIdx k).map fun (_, i) => kFnCtx i) =
      { funcs := (List.range' k fs.length).map fun j => some (Convert.funcName j) }
  | [] => rfl
  | p :: fs => by
    rw [List.zipIdx_cons, List.map_cons]
    change kFnCtx k ++ IdCtx.concat _ = _
    rw [concat_fnCtx (k + 1) fs]
    rfl

theorem kTypeCtx_i32 : kTypeCtx .i32 =
    { types := [some "t_0"], fields := [[]], typedefs := [some (funcRec (treeFT .i32), 0)] } := by
  simp only [kTypeCtx, tyNum, typeName_zero]

theorem kTypeCtx_i64 : kTypeCtx .i64 =
    { types := [some "t_1"], fields := [[]], typedefs := [some (funcRec (treeFT .i64), 0)] } := by
  simp only [kTypeCtx, tyNum, typeName_one]

/-- **Context assembly.** The type fields' and the function fields' contexts concatenate to
`kCtx n`. -/
theorem concat_kCtx (fs : List (String × KFn)) :
    IdCtx.concat (kTypeCtx .i32 :: kTypeCtx .i64 :: fs.zipIdx.map fun (_, i) => kFnCtx i) =
      kCtx fs.length := by
  change kTypeCtx .i32 ++ (kTypeCtx .i64 ++ IdCtx.concat _) = _
  rw [concat_fnCtx 0 fs, kTypeCtx_i32, kTypeCtx_i64, kCtx, kFuncNames, List.range_eq_range']
  rfl

theorem distinct_kFuncNames (n : Nat) : Distinct (kFuncNames n) := by
  have h : (kFuncNames n).filterMap id = (List.range n).map Convert.funcName := by
    simp [kFuncNames, List.filterMap_map]
  unfold Distinct
  rw [h]
  exact List.Nodup.map (fun _ _ h => funcName_inj h) List.nodup_range

theorem kCtx_ok (n : Nat) : (kCtx n).Ok := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact distinct_kFuncNames n
    | simp [Distinct, kCtx]

theorem kCtx_locals_ok (n : Nat) : (kCtx n ++ { locals := [some "x_0", some "x_1"] }).Ok := by
  have e : kCtx n ++ { locals := [some "x_0", some "x_1"] } =
      { types := [some "t_0", some "t_1"], fields := [[], []],
        typedefs := [some (funcRec (treeFT .i32), 0), some (funcRec (treeFT .i64), 0)],
        funcs := kFuncNames n ++ [], locals := [some "x_0", some "x_1"] } := rfl
  rw [e, List.append_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact distinct_kFuncNames n
    | simp [Distinct]

/-! ## The fields, for any function-field family -/

/-- The function fields a family `G` gives, in index order. -/
def fieldsOf (G : Nat → KFn → String → SExp) (fs : List (String × KFn)) : List SExp :=
  fs.zipIdx.map fun (p, i) => G i p.2 p.1

/-- The document of a family `G`: both type fields, then `G`'s function fields. -/
def docOf (G : Nat → KFn → String → SExp) (fs : List (String × KFn)) : SExp :=
  doc (kTypeTree .i32 :: kTypeTree .i64 :: fieldsOf G fs)

/-- What the module step needs of a function-field family: the hint pass names function `i`
and adds no implicit types, and `field?` reads the field in `kCtx n` as its declarations,
under `n ≤ 2 ^ 32` and calls below `n`. -/
structure FieldFamily (G : Nat → KFn → String → SExp) : Prop where
  hint : ∀ (R : IdCtx) (i : Nat) (f : KFn) (name : String),
    Source.fieldHintAt R (G i f name) = (kFnCtx i, [])
  field : ∀ (n i : Nat) (f : KFn) (name : String), n ≤ 2 ^ 32 → f.2.callsBelow n = true →
    (Source.field? (kCtx n) (G i f name)).map Subtype.val = some (kFnDecls f name, kFnCtx i, [])

theorem moduleFields_gen (G : Nat → KFn → String → SExp) (fs : List (String × KFn)) :
    (Source.moduleFields? (docOf G fs)).map Subtype.val =
      some (kTypeTree .i32 :: kTypeTree .i64 :: fieldsOf G fs) := by
  simp only [Source.moduleFields?, docOf, fieldsOf, doc, toList?_listOf,
    Option.bind_eq_bind, Option.bind_some]
  simp

theorem moduleFields_ktreesDoc (fs : List (String × KFn)) :
    (Source.moduleFields? (ktreesDoc fs)).map Subtype.val =
      some (kTypeTree .i32 :: kTypeTree .i64 :: kFnFields fs) :=
  moduleFields_gen kFnTree fs

theorem rawTypeNames_kType (t : IntType) :
    Source.rawTypeNames (kTypeTree t) = [some (Convert.typeName (tyNum t))] := by
  cases t <;> rfl

theorem rawTypeNames_kFn (i : Nat) (f : KFn) (name : String) :
    Source.rawTypeNames (kFnTree i f name) = [] := by
  simp only [Source.rawTypeNames, kFnTree, kFnHead, toList?_listOf, List.cons_append]
  rfl

/-- The type field with its name spelled out. -/
theorem kTypeTree_eq (t : IntType) : kTypeTree t =
    listOf [.atom (.sym "type"), .atom (.id (match t with | .i32 => "t_0" | .i64 => "t_1")),
      listOf [.atom (.sym "func"),
        listOf [.atom (.sym "param"), .atom (.sym (typeWord t)), .atom (.sym (typeWord t))],
        listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]]] := by
  cases t <;> simp only [kTypeTree, tyNum, typeName_zero, typeName_one]

theorem kTypeCtx_eq (t : IntType) : kTypeCtx t =
    { types := [some (match t with | .i32 => "t_0" | .i64 => "t_1")], fields := [[]],
      typedefs := [some (funcRec (treeFT t), 0)] } := by
  cases t
  · exact kTypeCtx_i32
  · exact kTypeCtx_i64

theorem hint_kType (R : IdCtx) (t : IntType) :
    Source.fieldHintAt R (kTypeTree t) = (kTypeCtx t, []) := by
  rw [kTypeTree_eq, kTypeCtx_eq]
  cases t <;> rfl

theorem field_kType (I : IdCtx) (t : IntType) :
    (Source.field? I (kTypeTree t)).map Subtype.val =
      some ([.type (funcRec (treeFT t))], kTypeCtx t, []) := by
  rw [kTypeTree_eq, kTypeCtx_eq]
  cases t <;> rfl

theorem functionType_kCtx (n : Nat) (t : IntType) :
    functionType? (kCtx n) (tyIdx t) =
      some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩ := by
  cases t <;> rfl

theorem mapCertified_cons {α β : Type} {R : α → β → Prop} (f : (a : α) → Option {b // R a b})
    (a : α) (as : List α) (va : β) (vas : List β) (ha : (f a).map Subtype.val = some va)
    (has : (Source.mapCertified f as).map Subtype.val = some vas) :
    (Source.mapCertified f (a :: as)).map Subtype.val = some (va :: vas) := by
  obtain ⟨⟨_, pa⟩, ha', rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨⟨_, pas⟩, has', rfl⟩ := Option.map_eq_some_iff.mp has
  simp [Source.mapCertified, ha', has']

theorem mapCertified_map {α β γ : Type} {R : α → β → Prop} (f : (a : α) → Option {b // R a b})
    (F : γ → α) (G : γ → β) : ∀ ys : List γ,
    (∀ y ∈ ys, (f (F y)).map Subtype.val = some (G y)) →
      (Source.mapCertified f (ys.map F)).map Subtype.val = some (ys.map G)
  | [], _ => rfl
  | y :: ys, h => mapCertified_cons f _ _ _ _ (h y List.mem_cons_self)
      (mapCertified_map f F G ys fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- **Both `field?` passes** in `kCtx n`, for any field family, under the source guards
`n ≤ 2 ^ 32` and calls below `n`. -/
theorem fields_gen (G : Nat → KFn → String → SExp) (hG : FieldFamily G)
    (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    (Source.mapCertified (Source.field? (kCtx fs.length))
      (kTypeTree .i32 :: kTypeTree .i64 :: fieldsOf G fs)).map Subtype.val = some (kOuts fs) := by
  refine mapCertified_cons _ _ _ _ _ (field_kType _ .i32)
    (mapCertified_cons _ _ _ _ _ (field_kType _ .i64) ?_)
  apply mapCertified_map
  rintro ⟨p, i⟩ hpi
  exact hG.field fs.length i p.2 p.1 hn (hc p (List.fst_mem_of_mem_zipIdx hpi))

theorem hints_gen (G : Nat → KFn → String → SExp) (hG : FieldFamily G) (R : IdCtx)
    (fs : List (String × KFn)) :
    (kTypeTree .i32 :: kTypeTree .i64 :: fieldsOf G fs).map (Source.fieldHintAt R) =
      (kTypeCtx .i32, []) :: (kTypeCtx .i64, []) ::
        fs.zipIdx.map fun (_, i) => (kFnCtx i, ([] : List Wasm.FuncType)) := by
  rw [List.map_cons, List.map_cons, hint_kType, hint_kType, fieldsOf, List.map_map]
  congr 2
  apply List.map_congr_left
  rintro ⟨p, i⟩ _
  exact hG.hint R i p.2 p.1

/-- The flat field `kFnTree` is a field family. -/
theorem family_kFnTree : FieldFamily kFnTree :=
  ⟨fun R i f name => hint_kFnTree R i f name, fun n i f name hn hc =>
    field_kFnTree (kCtx n) [] n i f name rfl (functionType_kCtx _ _) rfl rfl hn hc
      (kCtx_locals_ok _)⟩

theorem fields_kCtx (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    (Source.mapCertified (Source.field? (kCtx fs.length))
      (kTypeTree .i32 :: kTypeTree .i64 :: kFnFields fs)).map Subtype.val = some (kOuts fs) :=
  fields_gen kFnTree family_kFnTree fs hn hc

theorem hints_k (R : IdCtx) (fs : List (String × KFn)) :
    (kTypeTree .i32 :: kTypeTree .i64 :: kFnFields fs).map (Source.fieldHintAt R) =
      (kTypeCtx .i32, []) :: (kTypeCtx .i64, []) ::
        fs.zipIdx.map fun (_, i) => (kFnCtx i, ([] : List Wasm.FuncType)) :=
  hints_gen kFnTree family_kFnTree R fs

theorem ctxs_k (fs : List (String × KFn)) :
    ((kTypeCtx .i32, ([] : List Wasm.FuncType)) :: (kTypeCtx .i64, []) ::
        fs.zipIdx.map fun (_, i) => (kFnCtx i, ([] : List Wasm.FuncType))).map Prod.fst =
      kTypeCtx .i32 :: kTypeCtx .i64 :: fs.zipIdx.map fun (_, i) => kFnCtx i := by
  simp only [List.map_cons, List.map_map]
  congr 2

theorem uses_k (fs : List (String × KFn)) :
    ((kTypeCtx .i32, ([] : List Wasm.FuncType)) :: (kTypeCtx .i64, []) ::
        fs.zipIdx.map fun (_, i) => (kFnCtx i, ([] : List Wasm.FuncType))).flatMap Prod.snd =
      [] := by
  simp only [List.flatMap_cons, List.nil_append, List.flatMap_eq_nil_iff, List.mem_map]
  rintro _ ⟨⟨p, i⟩, _, rfl⟩
  rfl

theorem outCtxs_k (fs : List (String × KFn)) :
    (kOuts fs).map (·.2.1) =
      kTypeCtx .i32 :: kTypeCtx .i64 :: fs.zipIdx.map fun (_, i) => kFnCtx i := by
  simp only [kOuts, List.map_cons, List.map_map]
  congr 2

theorem outUses_k (fs : List (String × KFn)) : (kOuts fs).flatMap (·.2.2) = [] := by
  simp only [kOuts, List.flatMap_cons, List.nil_append, List.flatMap_eq_nil_iff, List.mem_map]
  rintro _ ⟨⟨p, i⟩, _, rfl⟩
  rfl

/-- **Provisional context**: the hint pass assembles `kCtx n`, with no implicit types. -/
theorem provisional_gen (G : Nat → KFn → String → SExp) (hG : FieldFamily G)
    (fs : List (String × KFn)) (R : IdCtx) :
    IdCtx.concat (((kTypeTree .i32 :: kTypeTree .i64 :: fieldsOf G fs).map
        (Source.fieldHintAt R)).map Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat (((kTypeTree .i32 :: kTypeTree .i64 ::
        fieldsOf G fs).map (Source.fieldHintAt R)).map Prod.fst)).typedefs
        (((kTypeTree .i32 :: kTypeTree .i64 :: fieldsOf G fs).map
          (Source.fieldHintAt R)).flatMap Prod.snd)) = kCtx fs.length := by
  rw [hints_gen G hG, ctxs_k, uses_k, concat_kCtx]
  exact append_implicit_nil _

theorem provisional_k (fs : List (String × KFn)) (R : IdCtx) :
    IdCtx.concat (((kTypeTree .i32 :: kTypeTree .i64 :: kFnFields fs).map
        (Source.fieldHintAt R)).map Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat (((kTypeTree .i32 :: kTypeTree .i64 ::
        kFnFields fs).map (Source.fieldHintAt R)).map Prod.fst)).typedefs
        (((kTypeTree .i32 :: kTypeTree .i64 :: kFnFields fs).map
          (Source.fieldHintAt R)).flatMap Prod.snd)) = kCtx fs.length :=
  provisional_gen kFnTree family_kFnTree fs R

/-- **Refined context**: the first pass's results assemble `kCtx n` again. -/
theorem refined_k (fs : List (String × KFn)) :
    IdCtx.concat ((kOuts fs).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((kOuts fs).map (·.2.1))).typedefs
        ((kOuts fs).flatMap (·.2.2))) = kCtx fs.length := by
  rw [outCtxs_k, outUses_k, concat_kCtx]
  exact append_implicit_nil _

/-! ## Declarations: ordering, start, `resolve` and `build` -/

/-- The declarations of the function fields from index `k`. -/
def kFnDeclsFrom (k : Nat) (fs : List (String × KFn)) : List Decl :=
  (fs.zipIdx k).flatMap fun (p, _) => kFnDecls p.2 p.1

theorem decls_k (fs : List (String × KFn)) :
    (kOuts fs).flatMap (·.1) =
      .type (funcRec (treeFT .i32)) :: .type (funcRec (treeFT .i64)) :: kFnDeclsFrom 0 fs := by
  simp only [kOuts, List.flatMap_cons, kFnDeclsFrom, List.flatMap_map]
  rfl

theorem mem_kFnDeclsFrom {k : Nat} {fs : List (String × KFn)} {d : Decl}
    (h : d ∈ kFnDeclsFrom k fs) : (∃ fn, d = .func fn) ∨ ∃ nm, d = .exportSelf nm := by
  simp only [kFnDeclsFrom, List.mem_flatMap] at h
  obtain ⟨⟨p, i⟩, _, hd⟩ := h
  simp only [kFnDecls, selfExports, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

theorem orderedAfter_of_noImport : ∀ (b : Bool) (ds : List Decl),
    (∀ d ∈ ds, d.isImport = false) → Source.orderedAfter b ds = true
  | _, [], _ => rfl
  | b, d :: ds, h => by
    simp only [Source.orderedAfter, h d List.mem_cons_self, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
    exact orderedAfter_of_noImport _ ds fun e he => h e (List.mem_cons_of_mem _ he)

/-- **Ordering**: there are no imports, so no import follows a definition. -/
theorem ordered_k (fs : List (String × KFn)) :
    Source.orderedAfter false ((kOuts fs).flatMap (·.1)) = true := by
  rw [decls_k]
  apply orderedAfter_of_noImport
  intro d hd
  simp only [List.mem_cons] at hd
  rcases hd with rfl | rfl | hd
  · rfl
  · rfl
  · rcases mem_kFnDeclsFrom hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- **Start**: there is no start declaration. -/
theorem startCount_k (fs : List (String × KFn)) : startCount ((kOuts fs).flatMap (·.1)) ≤ 1 := by
  unfold startCount
  rw [List.length_eq_zero_iff.mpr ?h]
  · exact Nat.zero_le 1
  case h =>
    rw [decls_k, List.filter_eq_nil_iff]
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · simp
    · simp
    · rcases mem_kFnDeclsFrom hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- The resolved function declarations from index `k`. -/
def kResolvedFrom (k : Nat) (fs : List (String × KFn)) : List Decl :=
  (fs.zipIdx k).flatMap fun (p, i) => [.func (kfnFunc p.2), .export_ ⟨p.1, .func (mkIdx i)⟩]

theorem resolveAux_k (k : Nat) : ∀ (fs : List (String × KFn)) (count : Space → Nat)
    (last : Option (Space × Nat)), count .func = k →
    resolveAux count last (kFnDeclsFrom k fs) = kResolvedFrom k fs
  | [], _, _, _ => rfl
  | p :: fs, count, last, hk => by
    have e1 : kFnDeclsFrom k (p :: fs) =
        .func (kfnFunc p.2) :: .exportSelf p.1 :: kFnDeclsFrom (k + 1) fs := rfl
    have e2 : kResolvedFrom k (p :: fs) =
        .func (kfnFunc p.2) :: .export_ ⟨p.1, .func (mkIdx k)⟩ :: kResolvedFrom (k + 1) fs := rfl
    rw [e1, e2]
    let count' : Space → Nat := fun s => if s = .func then count s + 1 else count s
    have e3 : resolveAux count last
        (.func (kfnFunc p.2) :: .exportSelf p.1 :: kFnDeclsFrom (k + 1) fs) =
        .func (kfnFunc p.2) :: ([.export_ ⟨p.1, externIdxOf .func (count .func)⟩] ++
          resolveAux count' (some (.func, count .func)) (kFnDeclsFrom (k + 1) fs)) := rfl
    rw [e3, resolveAux_k (k + 1) fs count' _ (by simp [count', hk]), hk]
    rfl

theorem resolve_k (fs : List (String × KFn)) :
    resolve ((kOuts fs).flatMap (·.1)) =
      .type (funcRec (treeFT .i32)) :: .type (funcRec (treeFT .i64)) :: kResolvedFrom 0 fs := by
  rw [decls_k]
  exact congrArg
    (fun r => Decl.type (funcRec (treeFT .i32)) :: Decl.type (funcRec (treeFT .i64)) :: r)
    (resolveAux_k 0 fs (fun _ => 0) none rfl)

theorem filterMap_kResolved_nil {X : Type} (h : Decl → Option X)
    (hf : ∀ fn, h (.func fn) = none) (he : ∀ e, h (.export_ e) = none) (k : Nat) :
    ∀ fs : List (String × KFn), (kResolvedFrom k fs).filterMap h = []
  | [] => rfl
  | p :: fs => by
    have e : kResolvedFrom k (p :: fs) =
        .func (kfnFunc p.2) :: .export_ ⟨p.1, .func (mkIdx k)⟩ :: kResolvedFrom (k + 1) fs := rfl
    rw [e, List.filterMap_cons, hf, List.filterMap_cons, he]
    exact filterMap_kResolved_nil h hf he (k + 1) fs

theorem filterMap_kResolved_funcs (h : Decl → Option Wasm.Func)
    (hf : ∀ fn, h (.func fn) = some fn) (he : ∀ e, h (.export_ e) = none) (k : Nat) :
    ∀ fs : List (String × KFn), (kResolvedFrom k fs).filterMap h = fs.map fun p => kfnFunc p.2
  | [] => rfl
  | p :: fs => by
    have e : kResolvedFrom k (p :: fs) =
        .func (kfnFunc p.2) :: .export_ ⟨p.1, .func (mkIdx k)⟩ :: kResolvedFrom (k + 1) fs := rfl
    rw [e, List.filterMap_cons, hf, List.filterMap_cons, he,
      filterMap_kResolved_funcs h hf he (k + 1) fs]
    rfl

theorem filterMap_kResolved_exports (h : Decl → Option Wasm.Export)
    (hf : ∀ fn, h (.func fn) = none) (he : ∀ e, h (.export_ e) = some e) (k : Nat) :
    ∀ fs : List (String × KFn), (kResolvedFrom k fs).filterMap h =
      (fs.zipIdx k).map fun (p, i) => ⟨p.1, .func (fidx i)⟩
  | [] => rfl
  | p :: fs => by
    have e : kResolvedFrom k (p :: fs) =
        .func (kfnFunc p.2) :: .export_ ⟨p.1, .func (mkIdx k)⟩ :: kResolvedFrom (k + 1) fs := rfl
    rw [e, List.filterMap_cons, hf, List.filterMap_cons, he,
      filterMap_kResolved_exports h hf he (k + 1) fs]
    rfl

theorem build_k (fs : List (String × KFn)) :
    build (.type (funcRec (treeFT .i32)) :: .type (funcRec (treeFT .i64)) ::
      kResolvedFrom 0 fs) [] =
      ktreesMod fs := by
  unfold build ktreesMod
  simp only [List.filterMap_cons]
  rw [filterMap_kResolved_funcs _ (fun _ => rfl) (fun _ => rfl),
    filterMap_kResolved_exports _ (fun _ => rfl) (fun _ => rfl)]
  repeat rw [filterMap_kResolved_nil _ (fun _ => rfl) (fun _ => rfl)]
  rfl

/-! ## `module?`, `parseSupported?` and `textCore` -/

open OpTreeWaxModule in
theorem fields_of_eq (G : Nat → KFn → String → SExp) (hG : FieldFamily G)
    (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) (I : IdCtx) (xs : List SExp)
    (hI : I = kCtx fs.length) (hxs : xs = kTypeTree .i32 :: kTypeTree .i64 :: fieldsOf G fs) :
    (Source.mapCertified (Source.field? I) xs).map Subtype.val = some (kOuts fs) := by
  subst hI hxs
  exact fields_gen G hG fs hn hc

open OpTreeWaxModule in
/-- **`module?` on the document of any field family** reads it as exactly `ktreesMod fs`. -/
theorem module_gen (G : Nat → KFn → String → SExp) (hG : FieldFamily G)
    (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    (Source.module? (docOf G fs)).map Subtype.val = some (ktreesMod fs) := by
  obtain ⟨⟨_, hf⟩, hm, hv⟩ := Option.map_eq_some_iff.mp (moduleFields_gen G fs)
  cases hv
  simp only [Source.module?, hm, Option.bind_eq_bind, Option.bind_some]
  rw [bind_of_val (fields_of_eq G hG fs hn hc _ _ ?h1 ?f1)]
  case h1 => exact provisional_gen G hG fs _
  case f1 => rfl
  rw [bind_of_val (fields_of_eq G hG fs hn hc _ _ ?h2 ?f2)]
  case h2 => exact refined_k fs
  case f2 => rfl
  split
  · split
    · split
      · split
        · simp only [Option.map_some, resolve_k, outUses_k]
          exact congrArg some (build_k fs)
        · exact absurd (startCount_k fs) ‹_›
      · exact absurd (ordered_k fs) ‹_›
    · exact absurd (refined_k fs ▸ kCtx_ok fs.length) ‹_›
  · exact absurd rfl ‹_›

theorem module_k (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    (Source.module? (ktreesDoc fs)).map Subtype.val = some (ktreesMod fs) :=
  module_gen kFnTree family_kFnTree fs hn hc

/-- The canonical parser rejects any such document: it needs exactly one top-level
`(module …)`. -/
theorem parseCanonical_gen (p : CanonicalPolicy) (G : Nat → KFn → String → SExp)
    (fs : List (String × KFn)) : parseCanonicalWith? p (docOf G fs) = none := by
  unfold parseCanonicalWith? parseModule?
  rw [docOf, doc, toList?_listOf]
  rfl

theorem parseCanonical_k (p : CanonicalPolicy) (fs : List (String × KFn)) :
    parseCanonicalWith? p (ktreesDoc fs) = none :=
  parseCanonical_gen p kFnTree fs

theorem parseSupported_gen (G : Nat → KFn → String → SExp) (hG : FieldFamily G)
    (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    parseSupported? (docOf G fs) = some (ktreesMod fs) := by
  unfold parseSupported?
  rw [parseCanonical_gen]
  exact module_gen G hG fs hn hc

theorem parseSupported_k (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    parseSupported? (ktreesDoc fs) = some (ktreesMod fs) :=
  parseSupported_gen kFnTree family_kFnTree fs hn hc

theorem callsBelow_fs (fs : List (String × KFn)) (h : callsOk fs = true) :
    ∀ p ∈ fs, p.2.2.callsBelow fs.length = true := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simpa using callsBelow_of_callsOk p.2.2 this

/-- **The whole read-back**: production `CoreWat.textCore` reads Wax's multi-function `.plain`
text as exactly `ktreesMod fs`. -/
theorem textCore_k (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    CoreWat.textCore (ktreesWatText fs) = some (ktreesMod fs) := by
  rw [CoreWat.textCore, sexpWatFullExec_ktreesWatText fs hlen hcalls hn, Option.bind_some]
  exact parseSupported_k fs (Nat.le_of_lt hlen) (callsBelow_fs fs hcalls)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule
