module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.Thms

@[expose] public section

/-! # Proofs: both field passes and the post-pass on `ktreesAstAt (mK ms)`, `MFn` outputs

This restates the `KTreesLowerPasses` composition for the `MFn` output `mfnLowered` (declared
locals included). Every body-independent stage comes from the public `KTreesLowerPrefix` and
`KTreesLowerDriver` headers. The only facts about the bodies the post-pass reads are
`BodyPlain`: every preorder instruction has no type reference and is not a `ref.func`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallLowerPasses

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem ok_bind' {ε α β : Type} (x : α) (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl

/-- The post-pass facts about a lowered body. -/
def BodyPlain (body : List Target.TInstr) : Prop :=
  ∀ i ∈ Target.preorderList body, Lower.typeRefs i = [] ∧
    (match i with | .refFunc (.id _) => False | _ => True)

theorem typeName_zero : Convert.typeName 0 = "t_0" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem typeName_one : Convert.typeName 1 = "t_1" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

variable (ms : List (String × MFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)

theorem fieldsAt_eq : ktreesAstAt (mK ms) T0 T1 Ls =
    [ktypeAt .i32 T0, ktypeAt .i64 T1] ++
      ((mK ms).zipIdx.zip Ls).map fun y => kfnAt y.1.2 y.1.1.2 y.1.1.1 y.2 := rfl

/-! ## The type fields, exactly -/

theorem valType_num (remap : String → String) (t : Silmaril.Wasm.IntType) :
    Lower.valType remap (Convert.numType (.int t)) = tval t := by
  cases t <;> rfl

theorem lowerField_ktypeAt (t : Silmaril.Wasm.IntType) (L : KTyLocs) (st : Lower.FieldState)
    (C : Lower.FieldCtx) :
    Lower.lowerField ⟨(ktypeAt t L).desc, L.field⟩ L.field (ktypeAt t L).desc st C =
      .ok { st with out := st.out ++ [ktypeField t], prov := st.prov ++ [.leaf C.run] } := by
  rw [Lower.lowerField.eq_def]
  cases t <;> simp [ktypeAt, ktypeField, Lower.recType, Lower.subType, Lower.funcType,
    valType_num, tval] <;> rfl

/-! ## The second pass on one function field -/

theorem lowerField_mfn (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat) (m : MFn)
    (name : String) (L : KFnLocs) (hg : C.globalsOnly = false) (hown : C.opts.owners = none)
    (hcol : C.opts.collectForms = false) (hag : C.allGlobals = []) (st : Lower.FieldState)
    (hE : st.env = E) (hEg : E.globals = []) (hK : MFnLowers C E i m name L) :
    Lower.lowerField ⟨(kfnAt i ⟨m.t, .param 0⟩ name L).desc, L.field⟩ L.field
        (kfnAt i ⟨m.t, .param 0⟩ name L).desc st C =
      .ok { st with out := st.out ++ [mfnLowered i m name],
                    prov := st.prov ++ [.func C.run (Lower.stmtNodes (fun _ _ => none)
                      (L.body.flatMap Conditions.instrItems))] } := by
  simp only [MFnLowers, kfnAt] at hK
  obtain ⟨typed, store, hel, hlow⟩ := hK
  rw [Lower.lowerField.eq_def]
  simp only [kfnAt, hg, hown, hcol, hag, hE, hEg, Bool.false_eq_true, ↓reduceIte, Lower.funcSigOf,
    ok_bind', pure_bind, List.filter_nil, List.append_nil]
  have hstart : ∀ (n : String) (lv sp : Loc), Lower.startFields n
      [{ name := "export",
         value := some (Instr.mk (InstrDesc.string none name.toUTF8.toList) lv {}),
         guard := none, span := sp }] = [] := fun _ _ _ => rfl
  have hguard : ∀ (n : String) (lv sp : Loc), Lower.guardedExportFields .func n
      [{ name := "export",
         value := some (Instr.mk (InstrDesc.string none name.toUTF8.toList) lv {}),
         guard := none, span := sp }] = .ok [] := fun _ _ _ => rfl
  simp only [Lower.liftDiag, hel, Except.mapError, ok_bind', hlow, hstart, hguard]
  simp [mfnLowered]
  rfl

/-- The provenance piece of function field `y` in the second pass. -/
def fnPiece (run : Nat) (y : ((String × KFn) × Nat) × KFnLocs) : Pipeline.Provenance.Piece :=
  .func run (Lower.stmtNodes (fun _ _ => none) (y.2.body.flatMap Conditions.instrItems))

/-- The `MFn`s of a list, indexed and located. -/
abbrev mTrip (ms : List (String × MFn)) (Ls : List KFnLocs) :
    List (((String × MFn) × Nat) × KFnLocs) :=
  ms.zipIdx.zip Ls

theorem lowerFieldsRec_fns (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (hg : C.globalsOnly = false)
    (hown : C.opts.owners = none) (hcol : C.opts.collectForms = false) (hag : C.allGlobals = [])
    (hEg : E.globals = []) :
    ∀ (L : List (((String × MFn) × Nat) × KFnLocs)),
      (∀ y ∈ L, MFnLowers C E y.1.2 y.1.1.2 y.1.1.1 y.2) →
      ∀ st : Lower.FieldState, st.env = E →
      Lower.lowerFieldsRec (L.map fun y => kfnAt y.1.2 ⟨y.1.1.2.t, .param 0⟩ y.1.1.1 y.2) st C =
        .ok { st with out := st.out ++ L.map (fun y => mfnLowered y.1.2 y.1.1.2 y.1.1.1),
                      prov := st.prov ++ L.map (fun y => .func C.run (Lower.stmtNodes
                        (fun _ _ => none) (y.2.body.flatMap Conditions.instrItems))) }
  | [], _, st, hE => by simp; rfl
  | y :: L, hK, st, hE => by
    simp only [List.map_cons, Lower.lowerFieldsRec]
    rw [show kfnAt y.1.2 ⟨y.1.1.2.t, .param 0⟩ y.1.1.1 y.2 =
      ⟨(kfnAt y.1.2 ⟨y.1.1.2.t, .param 0⟩ y.1.1.1 y.2).desc, y.2.field⟩ from rfl]
    simp only [Lower.lowerLocatedRec]
    rw [lowerField_mfn C E _ _ _ _ hg hown hcol hag st hE hEg (hK y (List.mem_cons_self ..)),
      ok_bind', lowerFieldsRec_fns C E hg hown hcol hag hEg L
        (fun z hz => hK z (List.mem_cons_of_mem _ hz))
        { st with out := st.out ++ [mfnLowered y.1.2 y.1.1.2 y.1.1.1],
                  prov := st.prov ++ [.func C.run (Lower.stmtNodes (fun _ _ => none)
                    (y.2.body.flatMap Conditions.instrItems))] } hE]
    simp

theorem zipIdx_mK (k : Nat) : ∀ ms : List (String × MFn),
    (mK ms).zipIdx k = (ms.zipIdx k).map (fun x => ((x.1.1, (⟨x.1.2.t, .param 0⟩ : KFn)), x.2))
  | [] => rfl
  | p :: ms => by
    simp only [mK, List.map_cons, List.zipIdx_cons, List.cons.injEq, true_and]
    exact zipIdx_mK (k + 1) ms

theorem mK_trip {β : Type} (g : ((String × KFn) × Nat) × KFnLocs → β) :
    ((mK ms).zipIdx.zip Ls).map g =
      (mTrip ms Ls).map (fun y => g (((y.1.1.1, ⟨y.1.1.2.t, .param 0⟩), y.1.2), y.2)) := by
  rw [zipIdx_mK 0 ms, List.zip_map_left, List.map_map]
  rfl

/-- The lowered output of the second pass. -/
abbrev mOut (ms : List (String × MFn)) (Ls : List KFnLocs) : List Target.Text.ModuleField :=
  [ktypeField .i32, ktypeField .i64] ++
    (mTrip ms Ls).map (fun y => mfnLowered y.1.2 y.1.1.2 y.1.1.1)

/-- **The second pass**, from the per-function success equations. -/
theorem lowerFields_second_eq (C : Lower.FieldCtx) (E : Elab.ModuleEnv)
    (hg : C.globalsOnly = false) (hown : C.opts.owners = none) (hcol : C.opts.collectForms = false)
    (hag : C.allGlobals = []) (hEg : E.globals = [])
    (hK : ∀ y ∈ mTrip ms Ls, MFnLowers C E y.1.2 y.1.1.2 y.1.1.1 y.2) :
    Lower.lowerFields C (ktreesAstAt (mK ms) T0 T1 Ls) { env := E } =
      .ok { env := E, out := mOut ms Ls,
            prov := [.leaf C.run, .leaf C.run] ++ (mTrip ms Ls).map (fun y => .func C.run
              (Lower.stmtNodes (fun _ _ => none) (y.2.body.flatMap Conditions.instrItems))) } := by
  simp only [Lower.lowerFields, fieldsAt_eq, List.cons_append, List.nil_append,
    Lower.lowerFieldsRec]
  rw [show ktypeAt .i32 T0 = ⟨(ktypeAt .i32 T0).desc, T0.field⟩ from rfl,
    show ktypeAt .i64 T1 = ⟨(ktypeAt .i64 T1).desc, T1.field⟩ from rfl]
  simp only [Lower.lowerLocatedRec]
  rw [lowerField_ktypeAt .i32 T0, ok_bind', lowerField_ktypeAt .i64 T1, ok_bind', mK_trip,
    lowerFieldsRec_fns C E hg hown hcol hag hEg _ hK _ rfl]
  rfl

theorem mFnLowers_congr {C C' : Lower.FieldCtx} (hc : C.cfg = C'.cfg) (hl : C.lanes = C'.lanes)
    (hi : C.info = C'.info) (E : Elab.ModuleEnv) (i : Nat) (m : MFn) (name : String)
    (L : KFnLocs) (h : MFnLowers C' E i m name L) : MFnLowers C E i m name L := by
  unfold MFnLowers at h ⊢
  rw [hc, hl, hi]
  exact h

theorem hasConditionalField_at :
    Lower.hasConditionalField (ktreesAstAt (mK ms) T0 T1 Ls) = false := by
  simp only [Lower.hasConditionalField, fieldsAt_eq, List.any_append, List.any_map]
  simp [ktypeAt, kfnAt]

/-! ## The lowered fields, for the post-pass -/

theorem preorder_plain_refs {body : List Target.TInstr} (h : BodyPlain body) :
    (Target.preorderList body).flatMap Lower.typeRefs = [] :=
  List.flatMap_eq_nil_iff.mpr fun i hi => (h i hi).1

theorem refFuncs_plain {body : List Target.TInstr} (h : BodyPlain body) :
    Lower.refFuncs (Target.preorderList body) = [] := by
  unfold Lower.refFuncs
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  have := (h i hi).2
  split <;> simp_all

theorem fieldInstrs_mfnLowered (i : Nat) (m : MFn) (name : String) :
    Lower.fieldInstrs (mfnLowered i m name) = Target.preorderList m.body := by
  simp [Lower.fieldInstrs, Lower.fieldInstrsRev, Lower.fieldInstrsLeaf, mfnLowered,
    List.reverseAux_eq]

theorem valRef_tval (t : Silmaril.Wasm.IntType) : Lower.valRef (tval t) = [] := by
  cases t <;> rfl

theorem fieldTypeRefs_mfnLowered (i : Nat) (m : MFn) (name : String) :
    Lower.fieldTypeRefs (mfnLowered i m name) = [Convert.typeName (tyNum m.t)] := by
  simp [Lower.fieldTypeRefs, Lower.fieldTypeRefsRev, Lower.fieldTypeRefsLeaf,
    mfnLowered, locLocals, valRef_tval, List.reverseAux_eq]

theorem refs_mfnLowered (i : Nat) (m : MFn) (name : String) (h : BodyPlain m.body) :
    Lower.fieldTypeRefs (mfnLowered i m name) ++
      (Lower.fieldInstrs (mfnLowered i m name)).flatMap Lower.typeRefs =
      [Convert.typeName (tyNum m.t)] := by
  rw [fieldTypeRefs_mfnLowered, fieldInstrs_mfnLowered, preorder_plain_refs h, List.append_nil]

theorem refs_mOut (hP : ∀ y ∈ mTrip ms Ls, BodyPlain y.1.1.2.body) :
    (mOut ms Ls).flatMap
      (fun f => Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs) =
      (mTrip ms Ls).map (fun y => Convert.typeName (tyNum y.1.1.2.t)) := by
  simp only [mOut, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_map]
  have h0 : ∀ t, Lower.fieldTypeRefs (ktypeField t) = [] := fun _ => rfl
  have h1 : ∀ t, Lower.fieldInstrs (ktypeField t) = [] := fun _ => rfl
  simp only [h0, h1, List.flatMap_nil, List.append_nil, List.nil_append]
  rw [List.flatMap_congr (fun y hy => refs_mfnLowered _ _ _ (hP y hy))]
  induction mTrip ms Ls <;> simp_all

theorem typeName_tyNum_not (t : Silmaril.Wasm.IntType) (p : String) (h : p = "<rec-reuse:" ∨
    p = "<func:") : (Convert.typeName (tyNum t)).startsWith p = false := by
  rcases h with rfl | rfl <;> cases t <;> simp [tyNum, typeName_zero, typeName_one]

theorem recSentinel_mOut (hP : ∀ y ∈ mTrip ms Ls, BodyPlain y.1.1.2.body) :
    List.find? (fun x => x.startsWith "<rec-reuse:")
      ((mOut ms Ls).flatMap
        (fun f => Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs)) =
      none := by
  rw [refs_mOut ms Ls hP, List.find?_eq_none]
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp [typeName_tyNum_not _ _ (Or.inl rfl)]

theorem mOut_eq (hlen : Ls.length = ms.length) : mOut ms Ls = (multiLowered ms).fields := by
  simp only [mOut, multiLowered, List.cons_append, List.nil_append]
  congr 2
  rw [show (fun y : ((String × MFn) × Nat) × KFnLocs => mfnLowered y.1.2 y.1.1.2 y.1.1.1) =
    (fun x : (String × MFn) × Nat => mfnLowered x.2 x.1.2 x.1.1) ∘ Prod.fst from rfl,
    ← List.map_map, List.map_fst_zip (by simp [hlen])]

theorem foldOrder_nil : Lower.HashOrder.foldOrder [] = [] := rfl

theorem synthesizedFields_mOut (remap : String → String)
    (hP : ∀ y ∈ mTrip ms Ls, BodyPlain y.1.1.2.body) :
    Lower.synthesizedFields remap [] (mOut ms Ls) true = [] := by
  unfold Lower.synthesizedFields
  rw [refs_mOut ms Ls hP]
  have hfilter : ((mTrip ms Ls).map (fun y => Convert.typeName (tyNum y.1.1.2.t))).filter
      (fun n => n.startsWith "<func:" || n == "<string>") = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    have h1 := typeName_tyNum_not y.1.1.2.t _ (Or.inr rfl)
    have h2 : (Convert.typeName (tyNum y.1.1.2.t) == "<string>") = false := by
      cases y.1.1.2.t <;> simp [tyNum, typeName_zero, typeName_one]
    simp [h1, h2]
  rw [hfilter]
  have hz : (mTrip ms Ls).flatMap
      (fun a => Lower.refFuncs (Target.preorderList a.1.1.2.body)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun y hy => refFuncs_plain (hP y hy)
  simp only [mOut, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_map,
    ktypeField, mfnLowered]
  simp [hz, foldOrder_nil]

/-! ## The driver -/

theorem customDescriptorsOn_at :
    Lower.customDescriptorsOn (ktreesAstAt (mK ms) T0 T1 Ls) {} = false := by
  simp [Lower.customDescriptorsOn, declaresCustomDescriptors_ktreesAstAt]

theorem names_mK : (mK ms).map Prod.fst = ms.map Prod.fst := by
  simp [mK, Function.comp_def]

theorem length_mK : (mK ms).length = ms.length := by simp [mK]

theorem lowerModule_at_of (hlen : Ls.length = ms.length) (hnd : (ms.map Prod.fst).Nodup)
    (hP : ∀ y ∈ mTrip ms Ls, BodyPlain y.1.1.2.body)
    (hK : ∀ y ∈ mTrip ms Ls, MFnLowers (kFieldCtxAt (mK ms) T0 T1 Ls)
      (kEnvAt (mK ms) T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2) :
    Lower.lowerModule (ktreesAstAt (mK ms) T0 T1 Ls) = .ok (multiLowered ms) := by
  have hlen' : Ls.length = (mK ms).length := by rw [length_mK]; exact hlen
  have hnd' : ((mK ms).map Prod.fst).Nodup := by rw [names_mK]; exact hnd
  have hcf : ∀ c e, Lower.Check.checkFeatures (ktreesAstAt (mK ms) T0 T1 Ls) false c e =
      .ok () := fun c e => by
    have := checkFeatures_ktreesAstAt (mK ms) T0 T1 Ls c e
    rwa [declaresCustomDescriptors_ktreesAstAt] at this
  unfold Lower.lowerModule Lower.lowerModuleProv Lower.lowerModuleAll
  simp only [expandSplices_ktreesAstAt, ok_bind', checkModule_ktreesAstAt _ T0 T1 Ls hlen' hnd',
    flattenConditionals_ktreesAstAt, collectEnv_ktreesAstAt, declaresCustomDescriptors_ktreesAstAt,
    checkCompactImports_ktreesAstAt, compactImportsOn_ktreesAstAt, pure_bind,
    customDescriptorsOn_at, Option.map_none, Option.getD_none]
  rw [hcf, ok_bind', lowerFields_first_ktreesAstAt _ T0 T1 Ls _ rfl, ok_bind']
  rw [lowerFields_second_eq ms T0 T1 Ls _ (kEnvAt (mK ms) T0 T1 Ls) ?hg ?hown ?hcol ?hag ?hEg
    ?hK, ok_bind']
  case hg => rfl
  case hown => rfl
  case hcol => rfl
  case hag => rfl
  case hEg => rfl
  case hK => exact fun y hy => mFnLowers_congr rfl rfl rfl _ _ _ _ _ (hK y hy)
  have hcond := hasConditionalField_at ms T0 T1 Ls
  have hro : Lower.reorderGuarded (mOut ms Ls ++ []) = mOut ms Ls := by
    rw [List.append_nil]
    apply reorderGuarded_of_noImportIf
    intro f hf
    simp only [mOut, List.mem_append, List.mem_cons, List.mem_map] at hf
    rcases hf with (rfl | rfl | h) | ⟨y, -, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · simp at h
    · exact ⟨rfl, rfl⟩
  simp only [recSentinel_mOut ms Ls hP, sigsOf_ktreesAstAt, hcond, Bool.not_false,
    synthesizedFields_mOut ms Ls _ hP, featureAnnotations_ktreesAstAt, ok_bind', hro]
  simp only [pure, Except.pure, Except.map, List.nil_append, mOut_eq ms Ls hlen]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallLowerPasses
