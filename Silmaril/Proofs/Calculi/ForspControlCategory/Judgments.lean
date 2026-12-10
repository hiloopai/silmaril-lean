module

public import Silmaril.Calculi.ForspControlCategory.Category.Thms
public import Silmaril.Calculi.ForspControlCategory.Institution.Defs

/-! # Tagged Forsp judgments are the relations of native port arrows -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open CategoryTheory ForspControl Silmaril.Logic.Institution
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {α Φ : Type} {m n : Nat} {a b : Entries Φ m} (M : Profile α Φ)

theorem behavior_compile (ha : Bounded M.native.input M.native.instr a n) :
    (M.atPorts m n).behavior (compile a) = (sourceRel M.native.input M.native.instr a n).rel := by
  let a' := fun i => (a i).mapInstr M.names
  have hb : Bounded M.base.input M.base.instr a' n := fun i x s k v t run =>
    ha i x s k v t ((Eval.mapInstr_iff M.names (fun _ _ _ _ _ => Iff.rfl)).mp run)
  have h := compile_eq M.exact hb
  apply Set.ext
  rintro ⟨i, j⟩
  change (∃ st out, st = frame [] i ∧
    ForspCategory.denote rules M.rel (ForspCategory.rename (alphabetMap α M.names) (compile a))
      st out ∧ out = .ok (frame [] j)) ↔ _
  rw [rename_compile]
  have same : (i, j) ∈ (targetRel M.rel (compile a') m n).rel ↔
      (i, j) ∈ (sourceRel M.native.input M.native.instr a n).rel := by
    rw [h]
    exact Eval.mapInstr_iff M.names (fun _ _ _ _ _ => Iff.rfl)
  constructor
  · rintro ⟨_, _, rfl, run, rfl⟩; exact same.mp run
  · exact fun run => ⟨_, _, rfl, same.mpr run, rfl⟩

theorem ports_eq (ha : Bounded M.native.input M.native.instr a n)
    (hb : Bounded M.native.input M.native.instr b n) :
    (M.atPorts m n).Sat (.eq (compile a) (compile b)) ↔ sourceArrow ha = sourceArrow hb := by
  change (M.atPorts m n).behavior _ = (M.atPorts m n).behavior _ ↔ _
  rw [behavior_compile M ha, behavior_compile M hb]
  exact ⟨fun h => Subtype.ext (RelCat.Hom.ext _ _ h), fun h => congrArg (fun f => f.val.rel) h⟩

end Silmaril.Calculi.ForspControlCategory.Proofs
