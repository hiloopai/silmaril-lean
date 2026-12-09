module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

public section

/-! # Proofs: condition occurrences commute with relocation

Each `occ…` walk and the matching `reloc…` map visit the same positions, and relocation maps
every condition it passes by `relocCond`. So the occurrences of a relocated syntax tree are the
relocated occurrences. The instruction syntax uses `Instr.rec` (fourteen motives) and module
fields use `ModuleField.rec`, as in `Proofs/Wasm/Wax/Full/Relocate`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.Reloc

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

variable (l : Loc)

theorem occInstr_reloc (y : Instr Loc) :
    occInstr (relocInstr l y) = (occInstr y).map (relocCond l) := by
  apply Instr.rec
    (motive_1 := fun d => occDesc (relocDesc l d) = (occDesc d).map (relocCond l))
    (motive_2 := fun y => occInstr (relocInstr l y) = (occInstr y).map (relocCond l))
    (motive_3 := fun a => occArm (relocArm l a) = (occArm a).map (relocCond l))
    (motive_4 := fun b => occBlock (relocBlock l b) = (occBlock b).map (relocCond l))
    (motive_5 := fun o => occOptInstr (relocOptInstr l o) = (occOptInstr o).map (relocCond l))
    (motive_6 := fun o => occOptBlock (relocOptBlock l o) = (occOptBlock o).map (relocCond l))
    (motive_7 := fun bs =>
      occNamedBlocks (relocNamedBlocks l bs) = (occNamedBlocks bs).map (relocCond l))
    (motive_8 := fun as => occArms (relocArms l as) = (occArms as).map (relocCond l))
    (motive_9 := fun is => occInstrs (relocInstrs l is) = (occInstrs is).map (relocCond l))
    (motive_10 := fun fs => occInits (relocInits l fs) = (occInits fs).map (relocCond l))
    (motive_11 := fun as =>
      occMatchArms (relocMatchArms l as) = (occMatchArms as).map (relocCond l))
    (motive_12 := fun p => occBlock (relocBlock l p.2) = (occBlock p.2).map (relocCond l))
    (motive_13 := fun p =>
      occOptInstr (relocOptInstr l p.2) = (occOptInstr p.2).map (relocCond l))
    (motive_14 := fun p => occBlock (relocBlock l p.2) = (occBlock p.2).map (relocCond l))
  all_goals intros
  all_goals
    simp_all [occInstr, occDesc, occArm, occBlock, occOptInstr, occOptBlock, occNamedBlocks,
      occArms, occInstrs, occInits, occMatchArms, relocInstr, relocDesc, relocArm, relocBlock,
      relocOptInstr, relocOptBlock, relocNamedBlocks, relocArms, relocInstrs, relocInits,
      relocMatchArms, List.map_append]

theorem occInstrs_reloc (is : List (Instr Loc)) :
    occInstrs (relocInstrs l is) = (occInstrs is).map (relocCond l) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [occInstrs, relocInstrs, occInstr_reloc, ih]

theorem occOptInstr_reloc (o : Option (Instr Loc)) :
    occOptInstr (relocOptInstr l o) = (occOptInstr o).map (relocCond l) := by
  cases o <;> simp [occOptInstr, relocOptInstr, occInstr_reloc]

theorem occAttrs_reloc (as : List Attribute) :
    occAttrs (as.map (relocAttribute l)) = (occAttrs as).map (relocCond l) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨n, v, g, s⟩
    cases g <;> simp_all [occAttrs, occAttr, relocAttribute, occOptInstr_reloc]

theorem occDataMode_reloc (d : DataMode Loc) :
    occDataMode (relocDataMode l d) = (occDataMode d).map (relocCond l) := by
  cases d <;> simp [occDataMode, relocDataMode, occInstr_reloc]

theorem occElemMode_reloc (d : ElemMode Loc) :
    occElemMode (relocElemMode l d) = (occElemMode d).map (relocCond l) := by
  cases d <;> simp [occElemMode, relocElemMode, occInstr_reloc]

theorem occField_reloc (f : ModuleField Loc) :
    occField (relocField l f) = (occField f).map (relocCond l) := by
  apply ModuleField.rec
    (motive_1 := fun f => occField (relocField l f) = (occField f).map (relocCond l))
    (motive_2 := fun b => occFieldBlock (relocFieldBlock l b) = (occFieldBlock b).map (relocCond l))
    (motive_3 := fun o =>
      occOptFieldBlock (relocOptFieldBlock l o) = (occOptFieldBlock o).map (relocCond l))
    (motive_4 := fun fs =>
      occLocatedFields (relocLocatedFields l fs) = (occLocatedFields fs).map (relocCond l))
    (motive_5 := fun f =>
      occLocatedField (relocLocatedField l f) = (occLocatedField f).map (relocCond l))
  all_goals intros
  all_goals
    simp_all [occField, occFieldBlock, occOptFieldBlock, occLocatedFields, occLocatedField,
      relocField, relocFieldBlock, relocOptFieldBlock, relocLocatedFields, relocLocatedField,
      occInstrs_reloc, occInstr_reloc, occOptInstr_reloc, occAttrs_reloc, occDecl, occDecls,
      relocImportDecl, occMemData, relocMemData, occDataMode_reloc, occElemMode_reloc,
      List.map_append, List.flatMap_map, List.map_flatMap]

theorem occModule_reloc (m : Module Loc) :
    occModule (relocModule l m) = (occModule m).map (relocCond l) := by
  induction m with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨f, lf⟩
    simp_all [occModule, relocModule, occLocatedFields, relocLocatedFields, occLocatedField,
      relocLocatedField, occField_reloc]

/-- Condition-freeness is invariant under relocation. -/
theorem occModule_reloc_eq_nil (m : Module Loc) :
    occModule (relocModule l m) = [] ↔ occModule m = [] := by
  rw [occModule_reloc, List.map_eq_nil_iff]

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.Reloc
