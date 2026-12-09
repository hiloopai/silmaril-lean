module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerPrefix

@[expose] public section

/-! # Proofs: body-independent lowering-driver stages on `ktreesAstAt`, at every location

* `flatMap_at_nil` gives the empty scans (feature annotations, inline signatures, reuse entries).
* The function-field step of the globals-only pass is the identity (`lowerField_func_globals`),
  by unfolding production `lowerField` under `globalsOnly`.
* The reuse scope is empty, so `Reuse.remap` returns its argument.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix

variable (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)

/-- A list map that is empty on both type fields and on every function field. -/
theorem flatMap_at_nil {β : Type} (g : Located (ModuleField Loc) → List β)
    (h0 : g (ktypeAt .i32 T0) = []) (h1 : g (ktypeAt .i64 T1) = [])
    (h2 : ∀ i f name L, g (kfnAt i f name L) = []) :
    (ktreesAstAt fs T0 T1 Ls).flatMap g = [] := by
  simp only [fieldsAt_eq, List.flatMap_append, List.flatMap_cons, h0, h1, List.flatMap_nil,
    List.nil_append, List.flatMap_eq_nil_iff, List.mem_map]
  rintro _ ⟨y, -, rfl⟩
  exact h2 _ _ _ _

theorem declaresCustomDescriptors_at :
    Lower.declaresCustomDescriptors (ktreesAstAt fs T0 T1 Ls) = false := by
  simp [Lower.declaresCustomDescriptors, fieldsAt_eq, ktypeAt, kfnAt]

theorem declares_at (n : String) :
    Lower.DeclaredFeatures.declares (ktreesAstAt fs T0 T1 Ls) n = false := by
  simp [Lower.DeclaredFeatures.declares, fieldsAt_eq, ktypeAt, kfnAt]

theorem usesCustomDescriptors_at :
    Lower.Check.usesCustomDescriptors (ktreesAstAt fs T0 T1 Ls) = false := by
  simp only [Lower.Check.usesCustomDescriptors, fieldsAt_eq, List.any_append, List.any_map]
  simp only [ktypeAt, kfnAt]
  have hv : ∀ t : Silmaril.Wasm.IntType,
      Lower.Check.valUsesExact (Convert.numType (.int t)) = false := by
    intro t; cases t <;> rfl
  simp [Lower.Check.funcUsesExact, hv]

theorem checkFeatures_at (declared cliOff enabled : Bool) (hd : declared = false) :
    Lower.Check.checkFeatures (ktreesAstAt fs T0 T1 Ls) declared cliOff enabled = .ok () := by
  subst hd
  simp [Lower.Check.checkFeatures, usesCustomDescriptors_at]
  rfl

theorem checkCompactImports_at (features : List (Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (ktreesAstAt fs T0 T1 Ls) features = .ok () := by
  simp [Lower.DeclaredFeatures.checkCompactImports, declares_at]

theorem compactImportsOn_at (c : Bool) :
    Lower.DeclaredFeatures.compactImportsOn (ktreesAstAt fs T0 T1 Ls) c = c := by
  simp [Lower.DeclaredFeatures.compactImportsOn, declares_at]

theorem featureAnnotations_at : Lower.featureAnnotations (ktreesAstAt fs T0 T1 Ls) = .ok [] := by
  unfold Lower.featureAnnotations
  rw [flatMap_at_nil fs T0 T1 Ls _ rfl rfl (fun _ _ _ _ => rfl)]
  rfl

theorem sigsOf_at : Lower.Reuse.sigsOf (ktreesAstAt fs T0 T1 Ls) = [] :=
  flatMap_at_nil fs T0 T1 Ls _ rfl rfl (fun _ _ _ _ => rfl)

theorem funcRefsOf_at (cd : Bool) :
    Lower.funcRefsOf (ktreesAstAt fs T0 T1 Ls) cd =
      (fs.zipIdx.zip Ls).map fun y =>
        (Convert.funcName y.1.2, Convert.typeName (tyNum y.1.1.2.1), cd) := by
  simp only [Lower.funcRefsOf, fieldsAt_eq, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.flatMap_map]
  simp [ktypeAt, kfnAt, flatMap_single]

/-! ## The globals-only pass -/

/-- In the globals-only pass, a function field leaves the state unchanged. -/
theorem lowerField_func_globals (f : Located (ModuleField Loc)) (l : Loc) (n : Ident)
    (typ : Option Ident) (sign : Option FuncType) (label : Option Ident)
    (body : List (Instr Loc)) (attrs : List Attribute) (st : Lower.FieldState)
    (C : Lower.FieldCtx) (hg : C.globalsOnly = true) :
    Lower.lowerField f l (.func n typ sign (label, body) attrs) st C = .ok st := by
  rw [Lower.lowerField, hg]
  dsimp only
  simp
  rfl

/-- The globals-only pass skips every function field. -/
theorem lowerFieldsRec_fns_globals (C : Lower.FieldCtx) (hg : C.globalsOnly = true) :
    ∀ (L : List (((String × KFn) × Nat) × KFnLocs)) (st : Lower.FieldState),
      Lower.lowerFieldsRec (L.map fun y => kfnAt y.1.2 y.1.1.2 y.1.1.1 y.2) st C = .ok st
  | [], st => rfl
  | y :: L, st => by
    simp only [List.map_cons, Lower.lowerFieldsRec, Lower.lowerLocatedRec, kfnAt]
    rw [lowerField_func_globals _ _ _ _ _ _ _ _ _ _ hg]
    exact lowerFieldsRec_fns_globals C hg L st

/-- **The globals-only pass** on the located module is the pass on its two type fields. -/
theorem lowerFields_globals_at (C : Lower.FieldCtx) (st : Lower.FieldState) :
    Lower.lowerFields { C with globalsOnly := true } (ktreesAstAt fs T0 T1 Ls) st =
      Lower.lowerFields { C with globalsOnly := true } [ktypeAt .i32 T0, ktypeAt .i64 T1] st := by
  simp only [Lower.lowerFields, fieldsAt_eq, List.cons_append, List.nil_append,
    Lower.lowerFieldsRec]
  congr 1; funext s0; congr 1; funext s1
  exact lowerFieldsRec_fns_globals _ rfl _ s1

/-! ## The type-reuse scope -/

theorem reuseTop_plain : (Lower.Reuse.top (ktreesAstAt fs T0 T1 Ls) []).plain = [] := by
  simp [Lower.Reuse.top, fieldsAt_eq, ktypeAt, kfnAt]

theorem reuseTop_scope : (Lower.Reuse.top (ktreesAstAt fs T0 T1 Ls) []).scope = [] := by
  simp only [Lower.Reuse.top, Lower.Reuse.entries, List.reverse_eq_nil_iff]
  rw [flatMap_at_nil fs T0 T1 Ls _ ?a ?b ?c]
  case a => rfl
  case b => rfl
  case c => intro _ _ _ _; rfl

/-- **The driver's remap is the identity** on this module: no declared type is reusable (each
has parameters) and no function has an inline-only signature. -/
theorem remap_at (vs : Option (List (String × FuncType))) (nm : String) :
    ({ Lower.Reuse.top (ktreesAstAt fs T0 T1 Ls) [] with visibleSigs := vs } : Lower.Reuse).remap
      nm = nm := by
  unfold Lower.Reuse.remap
  split
  · simp only [reuseTop_scope, List.lookup_nil]
    split <;> rfl
  · rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver
