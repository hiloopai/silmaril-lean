module

public import Silmaril.SSA.BlockSyntax.CSL.Defs
public import Silmaril.SSA.BlockSyntax.Concurrent.Thms
public import Silmaril.SSA.BlockSyntax.Hoare
public import Silmaril.SSA.TypedHoare.Examples

/-! # From native open CSL to a scheduled Hoare triple -/

public section

namespace Silmaril.SSA.BlockSyntax.Cell

open _root_.SSA SSA.Ref SSA.Std
open scoped ProdAlg
open TypedHoare.Concurrent (logic refined entry exit)

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The quotation reconstructs Krishnaswami's program, including both unused results. -/
theorem program_eq : program 𝔸 = Std.prog1 := rfl

/-- Reuse the source derivation without adding equations to the proof system. -/
theorem open_valid : CValidRegT (after 𝔸) (program 𝔸) (before 𝔸) :=
  (CDerOn.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
    (fun h => h.1 rfl) (fun h => h.2 rfl) (prog1_der (Ax := TypedHoare.Examples.noEquations 𝔸) .tot)).1

/-- The scheduled entry accepts the empty owned heap. -/
theorem initial : (PUnit.unit, SepAlg.emp) ∈ entry (before 𝔸) :=
  TypedHoare.Examples.can_start 𝔸

/-- Krishnaswami's open total proof closes because the parent discharges its obligations. -/
theorem total :
    ssa_total%[logic (refined (thr 𝔸))] {
      requires entry (before 𝔸);
      program 𝔸;
      ensures exit (after 𝔸)
    } :=
  TypedHoare.Examples.fork_join 𝔸

/-- The same quotation under the release/acquire interpretation. -/
theorem total_ra :
    ssa_total%[TypedHoare.Examples.ra 𝔸] {
      requires entry (before 𝔸);
      program 𝔸;
      ensures exit (after 𝔸)
    } :=
  Logic.Hoare.Typed.total_iff_le_wp.mpr (TypedHoare.Examples.fork_join_ra 𝔸)

/-- Every ambient heap admits an actual scheduled exit. -/
theorem has_exit (g : Heap 𝔸) :
    ∃ B x w, (model 𝔸).Mt.withSched.Exits (TypedHoare.Concurrent.scheduled (program 𝔸) .unit)
      g B x w :=
  TypedHoare.Concurrent.total_exit _ noInvent Heap.w1 (total 𝔸) (initial 𝔸)
    (SepAlg.join_comm (SepAlg.join_emp g))

/-- A well-typed annotation can still be false, even in partial mode. -/
theorem reject_empty :
    ¬ ssa_partial%[logic (refined (thr 𝔸))] {
      requires entry (before 𝔸);
      program 𝔸;
      ensures fun _ => ∅
    } := fun h => by
  obtain ⟨B, x, w, he⟩ := has_exit 𝔸 SepAlg.emp
  obtain ⟨_, _, _, _, _, _, _, _, hf⟩ := (h _ (initial 𝔸) _ rfl _ _ (SepAlg.join_emp _)).2 B x w he
  exact hf

end Silmaril.SSA.BlockSyntax.Cell
