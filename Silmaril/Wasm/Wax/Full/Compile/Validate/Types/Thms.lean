module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Types

public section

/-! # Extension type-definition rules: the checkers decide the judgements -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem checkDescriptorClause_iff {base : Nat} {g : Array BSubType} {i : Nat} {s : BSubType} :
    checkDescriptorClause base g i s = true ↔ DescriptorClauseOk base g i s :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkDescriptorClause_iff

theorem checkRecGroupDescriptors_iff {base : Nat} {g : Array BSubType} :
    checkRecGroupDescriptors base g = true ↔ RecGroupDescriptorsOk base g :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkRecGroupDescriptors_iff

theorem checkContDef_iff {types : Array BSubType} {s : BSubType} :
    checkContDef types s = true ↔ ContDefOk types s :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkContDef_iff

theorem checkSuperExt_iff {types : Array BSubType} {hsub : Nat → Nat → Bool} {s : BSubType} :
    checkSuperExt types hsub s = true ↔ SuperExtOk types hsub s :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkSuperExt_iff

theorem checkHeapType_iff {types : Array BSubType} {h : HeapType Nat} :
    checkHeapType types h = true ↔ HeapTypeOk types h :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkHeapType_iff

/-- A type without descriptor clauses satisfies the descriptor-clause rule. -/
theorem descriptorClauseOk_of_none {base : Nat} {g : Array BSubType} {i : Nat} {s : BSubType}
    (hd : s.descriptor = none) (hb : s.describes = none) : DescriptorClauseOk base g i s :=
  ⟨by simp [hd, hb], by simp [hd], by simp [hb]⟩

end Silmaril.Wasm.Wax.Full.Validate
