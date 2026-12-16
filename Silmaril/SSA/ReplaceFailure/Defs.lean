module

public import Silmaril.SSA.ReplaceEndpoints.Thms

/-! A fresh binder in the specification endpoint of Neel Krishnaswami's
replacement rule. See NOTICES/KrishnaswamiSSA for the pinned revision.

The producer returns unit. Its existential witness has type location.
The continuation uses only locally bound variables and returns a fresh location. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure
open Ref Nom SepAlg BaseStructure
abbrev I := Std.model ℕ
abbrev W := Heap ℕ
abbrev E := HeapTypicality.effects ℕ
/-- Only allocation is weakened. It may promise an arbitrary pointer instead of its input. -/
abbrev sg := Weakening.specs ℕ
abbrev S := Std.sig
abbrev U : S.Ty := .unit
abbrev V : S.Ty := .base .val
abbrev N : S.Ty := .base .loc
abbrev Reg (Γ : Ctx S) (T : S.Ty) := RTm I Γ (.arr T) .reg
variable {Γ : Ctx S}

/-- A singleton at the address in the pointer. Unsatisfiable for a numeric value. -/
def cell (v : Tm S .pure Γ V) : Assn I Γ where
  sat γ := {w | ∃ a, I.val v γ = Val.name a ∧ w = Heap.single a (.num 0)}
  smul_mem := by
    rintro π γ w ⟨a, e, rfl⟩
    refine ⟨π a, ?_, ?_⟩
    · rw [Model.val_smul, e]; rfl
    · rw [Heap.smul_single]; rfl

abbrev done : Reg Γ U := RTm.exit .unit
abbrev fresh : Reg Γ N := .new (RTm.exit (.var .z))

/-- Introduce a temporary resource, observe the unrestricted heap predicate, then remove the resource. -/
def probe (P : Assn I Γ) : Reg Γ U :=
  .inhale U P.wk (.observe U .top (.exhale U P.wk.wk.wk done))

abbrev arm : Reg (V :: Γ) U := probe (cell (.var .z))
/-- Generate a name, store the pointer in a different allocated cell, read it and free that cell. -/
abbrev issue : Reg Γ V := .new (Weakening.storeLoad .z)
/-- Use the returned pointer for the temporary resource. -/
abbrev trip : Reg Γ U := .slet (.lam arm) issue
/-- A final fresh result prevents read-only invariance on the whole continuation. -/
abbrev body : Reg Γ N := .slet (.lam fresh) trip

/-- The required exit owns no cells. -/
abbrev K : LTyR I Γ (.arr N) := .arr N .emp .one
/-- The unit postcondition does not depend on the hidden location. -/
abbrev Q : Assn I [U, N] := .emp
abbrev left : Reg [] N := .slet (.lam body) done
abbrev right : Reg [] N := ReplaceEndpoints.statement .emp Q body
end SSA.ReplaceFailure
