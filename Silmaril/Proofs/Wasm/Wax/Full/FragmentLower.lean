module

public import Silmaril.Wasm.Wax.Full.Fragment.Defs
public import Silmaril.Wasm.Wax.Elab.Defs

/-! # Proofs: the fragment lowering does not see `normModule` on bodies

Since #7764, `Wax.desugar` applies `Wax.normBlockType`, the same identification as
`Fragment.normBlockType`. Hence `desugar ∘ normInstr = desugar`, and lowering a module whose
attributes carry no instructions is unchanged by `normModule`.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs

open Silmaril.Wasm.Wax

theorem normBlockType_eq (t : Option Wax.BlockType) :
    Wax.normBlockType (Fragment.normBlockType t) = Wax.normBlockType t := by
  rcases t with _ | ⟨_ | _, _ | _⟩ <;> rfl

theorem desugar_norm (i : Wax.Instr) : desugar (normInstr i) = desugar i := by
  apply Wax.Instr.rec
    (motive_1 := fun i => desugar (normInstr i) = desugar i)
    (motive_2 := fun is => desugarList (normInstrs is) = desugarList is)
    (motive_3 := fun o => desugarOpt (normOptInstr o) = desugarOpt o)
    (motive_4 := fun o => desugarOptList (normOptBlock o) = desugarOptList o)
    (motive_5 := fun fs => desugarFields (normInits fs) = desugarFields fs)
    (motive_6 := fun p => desugarOpt (normOptInstr p.2) = desugarOpt p.2)
  all_goals intros
  case set x op v ih => cases op <;> simp [desugar, normInstr, ih]
  all_goals
    simp_all [desugar, desugarList, desugarOpt, desugarOptList, desugarFields, normInstr,
      normInstrs, normOptInstr, normOptBlock, normInits, normBlockType_eq]

theorem desugarList_norm (is : List Wax.Instr) : desugarList (normInstrs is) = desugarList is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [normInstrs, desugarList, desugar_norm, ih]

/-- An attribute whose value is absent or a literal (no nested instructions). -/
theorem normAttribute_plain (a : Wax.Attribute) (h : attrPlain a = true) : normAttribute a = a := by
  rcases a with ⟨n, _ | v⟩
  · rfl
  · cases v <;> simp_all [attrPlain, normAttribute, normOptInstr, normInstr]

theorem desugarField_norm (f : Wax.Field) (h : fieldAttrsPlain f = true) :
    desugarField (normField f) = desugarField f := by
  cases f with
  | func x t s lb body as =>
    simp only [fieldAttrsPlain, List.all_eq_true] at h
    simp [normField, desugarField, desugarList_norm,
      List.map_congr_left (fun a ha => normAttribute_plain a (h a ha))]
  | global x m t init as =>
    simp only [fieldAttrsPlain, List.all_eq_true] at h
    simp [normField, desugarField, desugar_norm,
      List.map_congr_left (fun a ha => normAttribute_plain a (h a ha))]
  | import_ m d =>
    simp only [fieldAttrsPlain, List.all_eq_true] at h
    rcases d with ⟨x, k, as⟩
    simp [normField, desugarField, normImportDecl,
      List.map_congr_left (fun a ha => normAttribute_plain a (h a ha))]
  | importGroup m ds =>
    simp only [fieldAttrsPlain, List.all_eq_true] at h
    simp only [normField, desugarField, Field.importGroup.injEq, true_and]
    conv_rhs => rw [← List.map_id ds]
    refine List.map_congr_left fun d hd => ?_
    rcases d with ⟨x, k, as⟩
    have := h _ hd
    simp [normImportDecl, List.map_congr_left (fun a ha => normAttribute_plain a (this a ha))]
  | types g => rfl
  | typeAlias x t => rfl

theorem lower_norm (m : Wax.Module) (h : m.all fieldAttrsPlain = true) :
    Wax.lower (normModule m) = Wax.lower m := by
  simp only [List.all_eq_true] at h
  unfold Wax.lower desugarModule normModule
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun f hf => desugarField_norm f (h f hf)

end Silmaril.Wasm.Wax.Full.Fragment.Proofs
