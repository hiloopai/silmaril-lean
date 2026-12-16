module

import Silmaril.SSA.Refinement.Outbox.N5

/-! An actual detached stop in Neel Krishnaswami's standard SC pool.
The run token permits every value. The principal post permits only zero. -/

namespace SSA.Refinement.Outbox

open Nom Pool N5 SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "E" => Pool.Env.still PUnit (emp : Resources A)

example (l t : A) :
    let p := part l (.num 0)
    let o := some (occupied l)
    let D := insert t (supp p ∪ supp (occupied l))
    let c : Code A := stopN (fun _ => ⊥)
    let σ := Cfg.one Tbl.nil t c p o
    Start E D Tbl.nil t p o .unit ∧ StopOk Std.Fml.sem (fun _ => {p}) o ∧
    Valid M Std.Fml.sem (fun _ => ∅) (fun _ => {p}) D c p ∧
    ∃ K τ, (sys M Std.Fml.sem E).step (D, σ, .unit) (K, τ, .unit) ∧
      τ.out.val t = none ∧ τ.rest = p := by
  intro p o D c σ
  have hs : Start E D Tbl.nil t p o .unit := by
    refine ⟨Pool.Env.still_named (by simp [supp_emp]), Finset.mem_insert_self .., Tbl.supports_nil,
      Finset.subset_union_left.trans (Finset.subset_insert ..), ?_, fun _ _ => rfl⟩
    intro Q ho
    have eq : occupied l = Q := Option.some.inj ho
    subst Q
    exact Finset.subset_union_right.trans (Finset.subset_insert ..)
  have hp : p ∈ (occupied l).sem := ⟨_, rfl⟩
  refine ⟨hs, fun _ => Set.singleton_subset_iff.mpr hp, ?_, ?_⟩
  · apply valid_of_safe monotone_const monotone_const
    exact Machine.safeD_stopRev
      (Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π)) rfl
  have hf : Fits Std.Fml.sem σ emp := ⟨_, fitsAt_one (join_emp _)⟩
  obtain ⟨z, hz⟩ := hf
  have h : Step M Std.Fml.sem σ emp t ∅ ∅ (((σ.dropThr t).setRest p).dropTok t) :=
    .stopRest (FMap.val_single_self ..) (tokOne_val_self t (some (occupied l))) hp rfl (join_emp _)
  exact ⟨_, _, .mk hz h (Finset.disjoint_empty_left _), rfl, rfl⟩

end SSA.Refinement.Outbox
