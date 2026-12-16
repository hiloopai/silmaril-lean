module

public import Silmaril.SSA.Refinement.RunValidityBridge.Stop
public import Silmaril.SSA.Refinement.Outbox.N5

/-! A shrinking stop post in Neel Krishnaswami’s standard heap. The start
uses the detached-stop client of RunValidity. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.RunValidity.Bridge.Proofs

open Ref Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {D : Finset A}

open Nom Pool SepAlg
local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "Peer" => Pool.Env.still PUnit (emp : Resources A)

/-- H2 can fail with a fixed return post if the stop post shrinks.
The detached thread owns a cell and has a token permitting the deposit. -/
theorem shrinking_stop (l t : A) :
    let p := part l (.num 0)
    let o := some (occupied l)
    let D := insert t (supp p ∪ supp (occupied l))
    let Sp := fun K : Finset A => {r | r = p ∧ K.card ≤ D.card}
    let c : Code A := stopN (fun _ => ⊥)
    Start Peer D Tbl.nil t p o .unit ∧ StopOk Std.Fml.sem Sp o ∧
    Fits Std.Fml.sem (Cfg.one Tbl.nil t c p o) emp ∧
    (M).SafeDRev Std.Fml.sem (fun _ => ∅) Sp D c p ∧
    ¬ SC.Pool.ValidRuns M Std.Fml.sem (fun _ => ∅) Sp D c p ∧
    ¬ RunValidity.ValidRuns M Std.Fml.sem (fun _ => ∅) Sp D c p := by
  intro p o D Sp c
  have he : Start Peer D Tbl.nil t p o .unit := by
    refine ⟨Pool.Env.still_named (by simp [supp_emp]), Finset.mem_insert_self .., Tbl.supports_nil,
      Finset.subset_union_left.trans (Finset.subset_insert ..), ?_, fun _ _ => rfl⟩
    intro Q ho
    obtain rfl := Option.some.inj ho
    exact Finset.subset_union_right.trans (Finset.subset_insert ..)
  have ho : StopOk Std.Fml.sem Sp o := fun _ _ ⟨eq, _⟩ => eq.symm ▸ ⟨_, rfl⟩
  have hf : Fits Std.Fml.sem (Cfg.one Tbl.nil t c p o) emp := ⟨_, fitsAt_one (join_emp _)⟩
  have hn : ¬ Pool.ValidRuns M Std.Fml.sem (fun _ => ∅) Sp D c p := by
    intro h
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
    have hb := ((Bridge.stop_iff he ho hf).mp h).2 (insert a D) (Finset.subset_insert ..)
    have bad := hb.2
    rw [Finset.card_insert_of_notMem ha] at bad
    exact Nat.not_succ_le_self _ bad
  refine ⟨he, ho, hf, ?_, hn, fun h => hn ((source_iff_event Heap.w1).mpr h)⟩
  exact Machine.safeD_stopRev
    (Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π)) ⟨rfl, le_rfl⟩

end SSA.Refinement.RunValidity.Bridge.Proofs
