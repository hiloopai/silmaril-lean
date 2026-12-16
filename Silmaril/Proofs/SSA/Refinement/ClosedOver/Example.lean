module

public import Silmaril.SSA.Refinement.ClosedOver.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms
import Silmaril.SSA.Refinement.ClosedOutcomes.Runs
import Silmaril.SSA.Refinement.Outbox.N5

/-! Connect Neel Krishnaswami's Std.n5 to Silmaril's completed N5 pool run. -/

public section

namespace SSA.Refinement.ClosedOver.Proofs

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

private theorem n5_wide (l : A) : Std.n5 l = Outbox.N5.wide l := by
  unfold Std.n5 fjThen fjK Outbox.N5.wide Outbox.N5.program
  simp only [Tree.ret_bind]
  congr 4
  funext u
  congr 1
  funext e
  exact nomatch e

local notation "R" => RAV.overT A

-- The positive SC witness has an empty idle frame. Reflect its outbox as
-- a scheduler return; the no-fault result now allows lifting that run.
theorem n5_exits (l : A) (V : RA.View A) (m : RAV.Mem A)
    (he : (R).erase m = Heap.single l (.num 0)) (hc : (R).Cur V m) (F : Finset A) :
    ∃ B V' m' pm, RPoolExitsV (R).MR (St.init (Tree.forget (Std.n5 l)), Views.init V) m
      B .unit V' m' ∧ Disjoint B F ∧ V ≤ V' ∧ Sub pm m' ∧ (R).Cur V' pm ∧
        (R).erase pm = Heap.single l (.num 0) := by
  have hl := Finset.mem_singleton_self l
  have hv := Std.n5_validRuns hl
  have cur : (R).CurAt V (Heap.single l (.num 0)) m :=
    ⟨m, ⟨emp, join_comm (join_emp _)⟩, he, hc⟩
  have nf := ClosedOver.not_faults hv cur
  have start := (Outbox.N5.starts hl hl).1
  have fit : FitsAt (Std.thrD16 A).sem
      (Cfg.closed l (Std.n5 l) (Std.statePart (Heap.single l (.num 0)))) emp ((R).erase m, emp) :=
    fitsAt_closed (by rw [he]; exact join_emp _)
  have inv := Linked.init hv (Finset.Subset.refl _) start fit cur
  obtain ⟨empty, _, reach⟩ := Outbox.N5.ends hl hl
  rw [← n5_wide] at reach
  obtain ⟨_, path⟩ := reach_still_iff.mp reach
  obtain ⟨_, _, last, _, exit⟩ := ClosedOutcomes.Related.run_back path _ _ inv.rel
  have done := last.corr.done_of_out empty (FMap.val_single_self ..)
  obtain ⟨_, _, _, ra, _⟩ := rpoolExits_of_poolExits R nf (exit .unit done)
  obtain ⟨_, ex⟩ := ra.exitsV
  obtain ⟨B, x, V', m', _, _, pm, f, τ, _, _, ex', hd, _, _, _, _, post, current, split, _⟩ :=
    inv.exits ex F
  exact ⟨B, V', m', pm, ex', hd, ex'.view_le R, ⟨f, join_comm split⟩, current,
    congrArg Prod.fst post⟩

-- The very first read can fail at zero even though the same heap
-- admits an SC proof. Use Krishnaswami's history-level race_example.
theorem stale_read (l : A) :
    ValidRuns (Std.modelD16 A).Mt (Std.thrD16 A).sem (Std.n5Post l) (fun _ => ∅)
      {l} (Std.readRet l) (Std.statePart (Heap.single l (.num 0))) ∧
    RPoolFault (R).MR (St.init (Tree.forget (Std.readRet l)), Views.init .zero)
      (RAV.ofHeap (Heap.single l (.num 0))) := by
  have hl := Finset.mem_singleton_self l
  constructor
  · exact Machine.SafeDRev.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      (Std.readRet_safeD hl fun _ => rfl)
  · have ht := St.tree_init_main ⟨{l}, Tree.forget_supports (Std.supports_readRet hl)⟩
    have hf := Tree.forget_node (𝔸 := A) (Fml := Std.Fml A) (S := (Std.modelD16 A).sig)
      (.inl (.inl Std.SEOpD16.read)) l (fun _ => Tree.ret PUnit.unit)
    exact .base (ht.trans (congrArg some hf)) (RAV.race_example l (.num 0)).1

end SSA.Refinement.ClosedOver.Proofs
