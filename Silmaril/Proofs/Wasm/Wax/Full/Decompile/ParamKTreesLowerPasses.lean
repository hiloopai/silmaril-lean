module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerDriver
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesSpaces
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Thms

@[expose] public section

/-! # Proofs: both field passes and the post-pass on `ktreesAstAt`, from per-function equations

* The type fields: `lowerField_ktypeAt` appends `ktypeField t` in either pass.
* The first pass, exactly (`lowerFields_first_of`).
* One function field in the second pass, from `KFnLowers` (`lowerField_kfnAt`), then all of them
  (`lowerFieldsRec_fns`, `lowerFields_second_eq`).
* The post-pass on the output `kOut`:
  - no `rec` sentinel (`recSentinel_kOut`);
  - no synthesized field (`synthesizedFields_kOut`);
  - reordering is the identity.
* `lowerModule_at_of`: production `Lower.lowerModule` on the located module.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver

variable (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)

/-! ## The type fields, exactly -/

theorem valType_num (remap : String → String) (t : Silmaril.Wasm.IntType) :
    Lower.valType remap (Convert.numType (.int t)) = tval t := by
  cases t <;> rfl

theorem recType_ktypeAt (remap : String → String) (t : Silmaril.Wasm.IntType) (L : KTyLocs) :
    (match (ktypeAt t L).desc with
      | .type_ r => Lower.recType remap r
      | _ => .error "") =
      .ok #[(some (Convert.typeName (tyNum t)),
        { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
          supertype := none, final := true, descriptor := none, describes := none })] := by
  cases t <;> rfl

/-- **One type field**, in either pass: production `lowerField` appends `ktypeField t`. -/
theorem lowerField_ktypeAt (t : Silmaril.Wasm.IntType) (L : KTyLocs) (st : Lower.FieldState)
    (C : Lower.FieldCtx) :
    Lower.lowerField ⟨(ktypeAt t L).desc, L.field⟩ L.field (ktypeAt t L).desc st C =
      .ok { st with out := st.out ++ [ktypeField t], prov := st.prov ++ [.leaf C.run] } := by
  rw [Lower.lowerField.eq_def]
  cases t <;> simp [ktypeAt, ktypeField, Lower.recType, Lower.subType, Lower.funcType,
    valType_num, tval] <;> rfl

/-! ## The second pass on one function field -/

theorem lowerField_kfnAt (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat) (f : KFn)
    (name : String) (L : KFnLocs) (hg : C.globalsOnly = false) (hown : C.opts.owners = none)
    (hcol : C.opts.collectForms = false) (hag : C.allGlobals = []) (st : Lower.FieldState)
    (hE : st.env = E) (hEg : E.globals = []) (hK : KFnLowers C E i f name L) :
    Lower.lowerField ⟨(kfnAt i f name L).desc, L.field⟩ L.field (kfnAt i f name L).desc st C =
      .ok { st with out := st.out ++ [kfnLowered i f name],
                    prov := st.prov ++ [.func C.run (Lower.stmtNodes (fun _ _ => none)
                      (L.body.flatMap Conditions.instrItems))] } := by
  obtain ⟨t, c⟩ := f
  simp only [KFnLowers, kfnAt] at hK
  obtain ⟨typed, store, hel, hlow⟩ := hK
  rw [Lower.lowerField.eq_def]
  simp only [kfnAt, hg, hown, hcol, hag, hE, hEg, Bool.false_eq_true, ↓reduceIte, Lower.funcSigOf,
    ok_bind, pure_bind, List.filter_nil, List.append_nil]
  have hstart : ∀ (n : String) (lv sp : Loc), Lower.startFields n
      [{ name := "export",
         value := some (Instr.mk (InstrDesc.string none name.toUTF8.toList) lv {}),
         guard := none, span := sp }] = [] := fun _ _ _ => rfl
  have hguard : ∀ (n : String) (lv sp : Loc), Lower.guardedExportFields .func n
      [{ name := "export",
         value := some (Instr.mk (InstrDesc.string none name.toUTF8.toList) lv {}),
         guard := none, span := sp }] = .ok [] := fun _ _ _ => rfl
  simp only [Lower.liftDiag, hel, Except.mapError, ok_bind, hlow, hstart, hguard]
  simp [kfnLowered]
  rfl

/-! ## The two passes, composed -/

/-- The provenance piece of function field `y` in the second pass. -/
def fnPiece (run : Nat) (y : ((String × KFn) × Nat) × KFnLocs) : Pipeline.Provenance.Piece :=
  .func run (Lower.stmtNodes (fun _ _ => none) (y.2.body.flatMap Conditions.instrItems))

theorem lowerFieldsRec_fns (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (hg : C.globalsOnly = false)
    (hown : C.opts.owners = none) (hcol : C.opts.collectForms = false) (hag : C.allGlobals = [])
    (hEg : E.globals = []) :
    ∀ (L : List (((String × KFn) × Nat) × KFnLocs)),
      (∀ y ∈ L, KFnLowers C E y.1.2 y.1.1.2 y.1.1.1 y.2) →
      ∀ st : Lower.FieldState, st.env = E →
      Lower.lowerFieldsRec (L.map fun y => kfnAt y.1.2 y.1.1.2 y.1.1.1 y.2) st C =
        .ok { st with out := st.out ++ L.map (fun y => kfnLowered y.1.2 y.1.1.2 y.1.1.1),
                      prov := st.prov ++ L.map (fnPiece C.run) }
  | [], _, st, hE => by simp; rfl
  | y :: L, hK, st, hE => by
    simp only [List.map_cons, Lower.lowerFieldsRec]
    rw [show kfnAt y.1.2 y.1.1.2 y.1.1.1 y.2 =
      ⟨(kfnAt y.1.2 y.1.1.2 y.1.1.1 y.2).desc, y.2.field⟩ from rfl]
    simp only [Lower.lowerLocatedRec]
    rw [lowerField_kfnAt C E _ _ _ _ hg hown hcol hag st hE hEg (hK y (List.mem_cons_self ..)),
      ok_bind, lowerFieldsRec_fns C E hg hown hcol hag hEg L
        (fun z hz => hK z (List.mem_cons_of_mem _ hz))
        { st with out := st.out ++ [kfnLowered y.1.2 y.1.1.2 y.1.1.1],
                  prov := st.prov ++ [.func C.run (Lower.stmtNodes (fun _ _ => none)
                    (y.2.body.flatMap Conditions.instrItems))] } hE]
    simp [fnPiece]

/-- **The second pass**, from the per-function success equations. -/
theorem lowerFields_second_eq (C : Lower.FieldCtx) (E : Elab.ModuleEnv)
    (hg : C.globalsOnly = false) (hown : C.opts.owners = none) (hcol : C.opts.collectForms = false)
    (hag : C.allGlobals = []) (hEg : E.globals = [])
    (hK : ∀ y ∈ fs.zipIdx.zip Ls, KFnLowers C E y.1.2 y.1.1.2 y.1.1.1 y.2) :
    Lower.lowerFields C (ktreesAstAt fs T0 T1 Ls) { env := E } =
      .ok { env := E,
            out := [ktypeField .i32, ktypeField .i64] ++
              (fs.zipIdx.zip Ls).map (fun y => kfnLowered y.1.2 y.1.1.2 y.1.1.1),
            prov := [.leaf C.run, .leaf C.run] ++ (fs.zipIdx.zip Ls).map (fnPiece C.run) } := by
  simp only [Lower.lowerFields, fieldsAt_eq, List.cons_append, List.nil_append,
    Lower.lowerFieldsRec]
  rw [show ktypeAt .i32 T0 = ⟨(ktypeAt .i32 T0).desc, T0.field⟩ from rfl,
    show ktypeAt .i64 T1 = ⟨(ktypeAt .i64 T1).desc, T1.field⟩ from rfl]
  simp only [Lower.lowerLocatedRec]
  rw [lowerField_ktypeAt .i32 T0, ok_bind, lowerField_ktypeAt .i64 T1, ok_bind,
    lowerFieldsRec_fns C E hg hown hcol hag hEg _ hK _ rfl]
  rfl

theorem kFnLowers_congr {C C' : Lower.FieldCtx} (hc : C.cfg = C'.cfg) (hl : C.lanes = C'.lanes)
    (hi : C.info = C'.info) (E : Elab.ModuleEnv) (i : Nat) (f : KFn) (name : String)
    (L : KFnLocs) (h : KFnLowers C' E i f name L) : KFnLowers C E i f name L := by
  unfold KFnLowers at h ⊢
  rw [hc, hl, hi]
  exact h

/-- **The first pass**, exactly. -/
theorem lowerFields_first_at (C : Lower.FieldCtx) (E : Elab.ModuleEnv) :
    Lower.lowerFields { C with globalsOnly := true } (ktreesAstAt fs T0 T1 Ls) { env := E } =
      .ok { env := E, out := [ktypeField .i32, ktypeField .i64],
            prov := [.leaf C.run, .leaf C.run] } := by
  rw [lowerFields_globals_at]
  simp only [Lower.lowerFields, Lower.lowerFieldsRec]
  rw [show ktypeAt .i32 T0 = ⟨(ktypeAt .i32 T0).desc, T0.field⟩ from rfl,
    show ktypeAt .i64 T1 = ⟨(ktypeAt .i64 T1).desc, T1.field⟩ from rfl]
  simp only [Lower.lowerLocatedRec]
  rw [lowerField_ktypeAt .i32 T0, ok_bind, lowerField_ktypeAt .i64 T1, ok_bind]
  rfl

/-! ## The lowered fields, for the post-pass -/

theorem typeRefs_ktcode {t : Silmaril.Wasm.IntType} (c : KTree t) :
    ∀ i ∈ c.tcode, Lower.typeRefs i = [] := by
  intro i hi
  rcases KTreesSpaces.mem_ktcode c i hi with ⟨x, rfl⟩ | ⟨k, rfl⟩ | ⟨op, rfl⟩ | ⟨j, rfl⟩ <;> rfl

theorem fieldInstrs_kfnLowered (i : Nat) (f : KFn) (name : String) :
    Lower.fieldInstrs (kfnLowered i f name) = f.2.tcode := by
  simp [Lower.fieldInstrs, Lower.fieldInstrsRev, Lower.fieldInstrsLeaf, kfnLowered,
    KTreesSpaces.preorder_ktcode, List.reverseAux_eq]

theorem fieldTypeRefs_kfnLowered (i : Nat) (f : KFn) (name : String) :
    Lower.fieldTypeRefs (kfnLowered i f name) = [Convert.typeName (tyNum f.1)] := by
  obtain ⟨t, c⟩ := f
  cases t <;> simp [Lower.fieldTypeRefs, Lower.fieldTypeRefsRev, Lower.fieldTypeRefsLeaf,
    kfnLowered, tval, Lower.valRef, List.reverseAux_eq]

theorem fieldInstrs_ktypeField (t : Silmaril.Wasm.IntType) :
    Lower.fieldInstrs (ktypeField t) = [] := rfl

theorem fieldTypeRefs_ktypeField (t : Silmaril.Wasm.IntType) :
    Lower.fieldTypeRefs (ktypeField t) = [] := rfl

theorem refFuncs_ktcode {t : Silmaril.Wasm.IntType} (c : KTree t) :
    Lower.refFuncs (Target.preorderList c.tcode) = [] := by
  unfold Lower.refFuncs
  rw [KTreesSpaces.preorder_ktcode]
  exact KTreesSpaces.filterMap_ktcode c _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

/-- The lowered output of the second pass. -/
abbrev kOut (fs : List (String × KFn)) (Ls : List KFnLocs) : List Target.Text.ModuleField :=
  [ktypeField .i32, ktypeField .i64] ++
    (fs.zipIdx.zip Ls).map (fun y => kfnLowered y.1.2 y.1.1.2 y.1.1.1)

theorem refs_kfnLowered (i : Nat) (f : KFn) (name : String) :
    Lower.fieldTypeRefs (kfnLowered i f name) ++
      (Lower.fieldInstrs (kfnLowered i f name)).flatMap Lower.typeRefs =
      [Convert.typeName (tyNum f.1)] := by
  rw [fieldTypeRefs_kfnLowered, fieldInstrs_kfnLowered,
    List.flatMap_eq_nil_iff.mpr (typeRefs_ktcode f.2), List.append_nil]

theorem refs_kOut :
    (kOut fs Ls).flatMap
      (fun f => Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs) =
      (fs.zipIdx.zip Ls).map (fun y => Convert.typeName (tyNum y.1.1.2.1)) := by
  simp only [kOut, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    fieldTypeRefs_ktypeField, fieldInstrs_ktypeField, List.flatMap_map, refs_kfnLowered,
    flatMap_single]
  simp

theorem typeName_tyNum_not (t : Silmaril.Wasm.IntType) (p : String) (h : p = "<rec-reuse:" ∨
    p = "<func:") : (Convert.typeName (tyNum t)).startsWith p = false := by
  rcases h with rfl | rfl <;> cases t <;>
    simp [tyNum, KTreesLex.typeName_zero, KTreesLex.typeName_one]

theorem recSentinel_kOut :
    List.find? (fun x => x.startsWith "<rec-reuse:")
      ((kOut fs Ls).flatMap
        (fun f => Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs)) =
      none := by
  rw [refs_kOut, List.find?_eq_none]
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp [typeName_tyNum_not _ _ (Or.inl rfl)]

theorem kOut_eq (hlen : Ls.length = fs.length) : kOut fs Ls = (ktreesLowered fs).fields := by
  simp only [kOut, ktreesLowered, List.cons_append, List.nil_append]
  congr 2
  rw [show (fun y : ((String × KFn) × Nat) × KFnLocs => kfnLowered y.1.2 y.1.1.2 y.1.1.1) =
    (fun x : (String × KFn) × Nat => kfnLowered x.2 x.1.2 x.1.1) ∘ Prod.fst from rfl,
    ← List.map_map, List.map_fst_zip (by simp [hlen])]

theorem foldOrder_nil : Lower.HashOrder.foldOrder [] = [] := rfl

theorem flatMap_const_nil {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
  simp

theorem synthesizedFields_kOut (remap : String → String) :
    Lower.synthesizedFields remap [] (kOut fs Ls) true = [] := by
  unfold Lower.synthesizedFields
  rw [refs_kOut]
  have hfilter : ((fs.zipIdx.zip Ls).map (fun y => Convert.typeName (tyNum y.1.1.2.1))).filter
      (fun n => n.startsWith "<func:" || n == "<string>") = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    have h1 := typeName_tyNum_not y.1.1.2.1 _ (Or.inr rfl)
    have h2 : (Convert.typeName (tyNum y.1.1.2.1) == "<string>") = false := by
      cases y.1.1.2.1 <;> simp [tyNum, KTreesLex.typeName_zero, KTreesLex.typeName_one]
    simp [h1, h2]
  rw [hfilter]
  simp only [kOut, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_map,
    ktypeField, kfnLowered, refFuncs_ktcode]
  simp [foldOrder_nil, flatMap_const_nil]

/-! ## The driver -/

/-- The first pass, for any context in globals-only mode. -/
theorem lowerFields_first_of (C : Lower.FieldCtx) (hg : C.globalsOnly = true) (E : Elab.ModuleEnv) :
    Lower.lowerFields C (ktreesAstAt fs T0 T1 Ls) { env := E } =
      .ok { env := E, out := [ktypeField .i32, ktypeField .i64],
            prov := [.leaf C.run, .leaf C.run] } := by
  simp only [Lower.lowerFields, fieldsAt_eq, List.cons_append, List.nil_append,
    Lower.lowerFieldsRec]
  rw [show ktypeAt .i32 T0 = ⟨(ktypeAt .i32 T0).desc, T0.field⟩ from rfl,
    show ktypeAt .i64 T1 = ⟨(ktypeAt .i64 T1).desc, T1.field⟩ from rfl]
  simp only [Lower.lowerLocatedRec]
  rw [lowerField_ktypeAt .i32 T0, ok_bind, lowerField_ktypeAt .i64 T1, ok_bind,
    lowerFieldsRec_fns_globals C hg]
  rfl

theorem customDescriptorsOn_at :
    Lower.customDescriptorsOn (ktreesAstAt fs T0 T1 Ls) {} = false := by
  simp [Lower.customDescriptorsOn, declaresCustomDescriptors_at]

theorem lowerModule_at_of (hlen : Ls.length = fs.length) (hnd : (fs.map Prod.fst).Nodup)
    (hK : ∀ y ∈ fs.zipIdx.zip Ls,
      KFnLowers (kFieldCtxAt fs T0 T1 Ls) (kEnvAt fs T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2) :
    Lower.lowerModule (ktreesAstAt fs T0 T1 Ls) = .ok (ktreesLowered fs) := by
  unfold Lower.lowerModule Lower.lowerModuleProv Lower.lowerModuleAll
  simp only [expandSplices_at, ok_bind, KTreesLowerPrefix.checkModule_at fs T0 T1 Ls hlen hnd,
    flattenConditionals_at, collectEnv_at, declaresCustomDescriptors_at, checkCompactImports_at,
    compactImportsOn_at, pure_bind, customDescriptorsOn_at, Option.map_none, Option.getD_none]
  rw [lowerFields_first_of fs T0 T1 Ls _ rfl, ok_bind,
    checkFeatures_at fs T0 T1 Ls false _ _ rfl, ok_bind]
  rw [lowerFields_second_eq fs T0 T1 Ls _ (kEnvAt fs T0 T1 Ls) ?hg ?hown ?hcol ?hag ?hEg ?hK,
    ok_bind]
  case hg => rfl
  case hown => rfl
  case hcol => rfl
  case hag => rfl
  case hEg => rfl
  case hK => exact fun y hy => kFnLowers_congr rfl rfl rfl _ _ _ _ _ (hK y hy)
  have hcond := hasConditionalField_at fs T0 T1 Ls
  have hro : Lower.reorderGuarded (kOut fs Ls ++ []) = kOut fs Ls := by
    rw [List.append_nil]
    apply reorderGuarded_of_noImportIf
    intro f hf
    simp only [kOut, List.mem_append, List.mem_cons, List.mem_map] at hf
    rcases hf with (rfl | rfl | h) | ⟨y, -, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · simp at h
    · exact ⟨rfl, rfl⟩
  simp only [recSentinel_kOut, sigsOf_at, hcond, Bool.not_false, synthesizedFields_kOut,
    featureAnnotations_at, ok_bind, hro]
  simp only [pure, Except.pure, Except.map, List.nil_append, kOut_eq fs Ls hlen]
  rfl

/-! ## The lowering obligation, from per-function equations -/

/-- **`Task.lowerKTrees fs`**, given distinct export names and, at every location record the
parser can produce, the per-function success equations. -/
theorem lowerKTrees_of (fs : List (String × KFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hF : ∀ T0 T1 Ls, Ls.length = fs.length → BodiesOk fs Ls →
      ∀ y ∈ fs.zipIdx.zip Ls,
        KFnLowers (kFieldCtxAt fs T0 T1 Ls) (kEnvAt fs T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2) :
    Task.lowerKTrees fs := by
  intro p hp
  obtain ⟨T0, T1, Ls, rfl, hlen, hok⟩ := ktreesAstAt_of_sameUpToLoc fs hp
  exact lowerModule_at_of fs T0 T1 Ls hlen hnd (hF T0 T1 Ls hlen hok)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses
