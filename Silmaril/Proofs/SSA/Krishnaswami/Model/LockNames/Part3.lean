module

public import Silmaril.SSA.Krishnaswami.Model.LockNames.Part2.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/LockNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.LockNames

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_takeThread_faults_lock (l a : 𝔸) :
    (Machine.lockMachine (listLocks l)).Faults (takeThread l)
      (cell2 l a, (Free.some {()} : Free Unit)) := by
  have hi : Function.Injective fun _ : Unit => takeA l := fun i j _ => Subsingleton.elim i j
  have hr : Function.Injective fun _ : Unit => relT l := fun i j _ => Subsingleton.elim i j
  have hne : ∀ i j : Unit, (fun _ : Unit => takeA l) i ≠ (fun _ : Unit => relT l) j :=
    fun _ _ => takeA_ne_relT l
  refine (listLocks l).twice_faults (supports_takeThread l) (i := ()) (bA := ()) (bR := ())
    ((Machine.famOp_acq hi (i := ())).2 rfl) ((Machine.famOp_rel hr hne (i := ())).2 rfl)
    ((Machine.famOk_acq hi hne (i := ())).2 rfl) ((Machine.famOk_rel hr hne (i := ())).2 rfl)
    (Machine.famOp_none.2 ⟨fun _ h => ?_, fun _ h => ?_⟩)
    (Machine.famOp_none.2 ⟨fun _ h => ?_, fun _ h => ?_⟩)
    (step_readT l a) (Set.mem_singleton _) (step_faultA _) (Finset.mem_singleton_self ())
  · have := (ActSig.Act.mk.inj h).1
    cases this
  · have := (ActSig.Act.mk.inj h).1
    cases this
  · have := (ActSig.Act.mk.inj h).1
    cases this
  · have e : (botFam : Fam 𝔸 Unit (Heap 𝔸)) = listFam l := eq_of_heq (ActSig.Act.mk.inj h).2
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({l} : Finset 𝔸)
    have hm : cell2 l b ∈ (listFam l).sat () := ⟨b, fun e => hb (by simp [e]), rfl⟩
    rw [← e] at hm
    exact hm.elim

end SSA.LockNames
