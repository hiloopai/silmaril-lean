module

public import Silmaril.SSA.Refinement.RunValidity.Thms
public import Silmaril.SSA.Refinement.Outbox.N5
public import Silmaril.SSA.Krishnaswami9BA.Std.Example.Thms

/-! **Neel Krishnaswami**'s standard allocation, write and join program
and N5, interpreted with decision 67. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.RunValidity.Examples

open Nom SepAlg Ref _root_.SSA.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "P" => obsAD16 (thrD16 A) [] ⊤ ∅

/-- The exit asserts an empty lockset, result 1 and an empty heap. -/
@[expose] noncomputable def exits (A : Type) [DecidableEq A] [Infinite A] :
    LTyRD16 (thrD16 A).parts [] (.arr (Ty.base SBase.val)) :=
  LTyRD16.arr (S := sigD16) (Γ := []) (I := (thrD16 A).parts) (Ty.base SBase.val)
    ((obsAD16 (thrD16 A) [Ty.base SBase.val] ⊤ ∅).star post1D16) Fx.one

/-- The child writes 1 to the allocated cell. The parent joins, reads,
frees the cell and exits. All of the model and derivation premises are discharged. -/
theorem program : Institution.Region (exits A) prog19BA P :=
  (sound_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h => h.1 rfl) (fun h => h.2 rfl) (prog1_der9BA (𝔸 := A) (Ax := fun _ _ _ _ => False) .part)).1

/-- The contract at the empty heap. No table, run token or peer has been fixed. -/
theorem program_runs (D : Finset A) :
    ValidRuns (modelD16 A).Mt (thrD16 A).sem (fun _ => postDD16 (exits A) PUnit.unit (.obs ⊤ ∅))
      (fun _ => ∅) D ((prog19BA (𝔸 := A)).den PUnit.unit) emp :=
  Institution.region_iff.mp program PUnit.unit (emp, .obs ⊤ ∅) ⟨rfl, rfl⟩ D
    (by change supp (𝔸 := A) PUnit.unit ⊆ D; simp [supp_punit])
    (by change supp (emp : Part A (Heap A) (Fml A)) ⊆ D; simp [supp_emp])

open Outbox.N5

/-- Exact run post for fixed wide annotations, despite failure of the
universal join premise of the annotated proof method. -/
theorem n5 {l : A} {D : Finset A} (hl : l ∈ D) :
    ValidRuns (modelD16 A).Mt Fml.sem (fun _ => {x | x.2 ∈ (zero l).sem})
      (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
    ¬ (modelD16 A).Mt.SafeDRev Fml.sem (fun _ => {x | x.2 ∈ (zero l).sem})
      (fun _ => ∅) D (wide l) (part l (.num 0)) :=
  ⟨of_outbox (separation hl).1, (separation hl).2⟩

end SSA.Refinement.RunValidity.Examples
