module

import Silmaril.SSA.Refinement.RunValidity.Examples

/-! An actual stop with a nonempty post in Neel Krishnaswami's pool.
Adapted from the detached-stop client in refinement-outbox. -/

namespace SSA.Refinement.RunValidity

open Nom Pool Outbox.N5 SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "Peer" => Pool.Env.still PUnit (emp : Resources A)

example (l t : A) :
    let p := part l (.num 0)
    let o := some (occupied l)
    let D := insert t (supp p ∪ supp (occupied l))
    let c : Code A := stopN (fun _ => ⊥)
    let v := (D, Cfg.one Tbl.nil t c p o, PUnit.unit)
    Start Peer D Tbl.nil t p o .unit ∧ StopOk Std.Fml.sem (fun _ => {p}) o ∧
    ∃ y, StopStep M Std.Fml.sem Peer t p v y ∧ (sys M Std.Fml.sem Peer).step v y ∧
      y.2.1.rest = p ∧ y.2.1.out.val t = none := by
  intro p o D c v
  have he : Start Peer D Tbl.nil t p o .unit := by
    refine ⟨Pool.Env.still_named (by simp [supp_emp]), Finset.mem_insert_self .., Tbl.supports_nil,
      Finset.subset_union_left.trans (Finset.subset_insert ..), ?_, fun _ _ => rfl⟩
    intro Q ho
    obtain rfl := Option.some.inj ho
    exact Finset.subset_union_right.trans (Finset.subset_insert ..)
  have ho : StopOk Std.Fml.sem (fun _ => {p}) o :=
    fun _ => Set.singleton_subset_iff.mpr ⟨_, rfl⟩
  have hv : ValidRuns M Std.Fml.sem (fun _ => ∅) (fun _ => {p}) D c p :=
    of_fixed (Machine.safeD_stopRev
      (Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π)) rfl)
  have hf : Fits Std.Fml.sem v.2.1 emp := ⟨_, fitsAt_one (join_emp _)⟩
  have hn := (hv.prefixes Peer _ _ _ _ _ (Finset.Subset.refl _) he ho hf v (.refl _)).1
  obtain ⟨⟨K, τ, q⟩, hy⟩ := can_stop (E := Peer) (q := .unit) hf hn (FMap.val_single_self t (c, p))
  refine ⟨he, ho, _, hy, hy.step, ?_⟩
  obtain ⟨_, Q, _, _, ht | ⟨_, r, hj, rfl⟩⟩ := hy.deposit
  · cases ht.1
  · exact ⟨join_func hj (join_emp p), rfl⟩

end SSA.Refinement.RunValidity
