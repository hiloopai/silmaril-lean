module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Names

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
open _root_.SSA Nom SepAlg Pool RAModelBridge
open Silmaril.X86.MemoryModel.Tso MixedScheduler RaceUB
open scoped Pointwise ProdAlg

variable {X : Type} [Nominal Nat X] {s s' : Parts Nat X} {g : Piece} {o : Rights}
  {root : Nat} {q q' : Site X} {w w' : Heap Nat} {D B : Finset Nat} {m m' : Mem}

/- Specialize Krishnaswami's PoolClosed4 base step. The new local
domain fits inside the old one because the peer remainder is unchanged. -/

private theorem base {i : Thr Nat} {k : (Sig Nat).Kind} {v : (Sig Nat).Arg k}
    {κ : (Sig Nat).Ret k → SchedulerRA.Tree X} {b : (Sig Nat).Ret k}
    (inv : SourceAt root q w g D s) (acc : Accounts s g o)
    (node : q.pool.tree i = some (SSA.Tree.node ⟨.inl k, v⟩ κ))
    (go : (Std.model Nat).Mt.ActStep ⟨k, v⟩ w ∅ b w')
    (dom : w'.dom ⊆ w.dom) (names : supp w' ⊆ q.known) (eq : SchedulerRA.agrees m' w') :
    At root ⟨q.pool.setTree i (κ b), q.known⟩ m' o := by
  obtain ⟨hr, hD, hs, hw⟩ := inv
  obtain ⟨τ, hf⟩ := hr.whole
  have hc := hr.corr
  obtain ⟨v₁, f, p, hp, e, rfl⟩ := hc.node node (fun h => nomatch h)
  obtain rfl : v = v₁ := e.symm
  have hi := St.mem_threads.mpr ⟨_, node⟩
  have safe := (hr.safe _ _ _ hp).unfold.base k v f rfl
  let _ : SepAlg Piece := (inferInstance : NomSepAlg Nat Piece).toSepAlg
  obtain ⟨E, hE, hj⟩ := BigJoin.take (L := Piece) hf.prod (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hp))
  rw [Cfg.part_thr_of hp] at hj
  obtain ⟨h', hj', _⟩ := (safe E.1 w hj.1).2 ∅ b w' go (Finset.disjoint_empty_left _)
  have st := Pool.Step.base (sem := (Std.thr Nat).sem) hp hE hj go hj'
  have fit := (fitsAt_base hf hp hE hj hj' (f b)).2
  obtain ⟨D', h1, h2⟩ := hr.gstep hf st (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    ⟨τ, fit⟩ fun sup => (hc.mono3 _ _).setThr hi hp _ _ (sup _ _ _ (FMap.val_insert_self _ _ _))
  have res := reserve hr hD hs hw h1
  rw [Finset.union_empty] at res
  refine ⟨w', g, D', _, eq, ⟨h2, res.1, res.2, names⟩, ?_⟩
  unfold Accounts
  rw [Cfg.part_setThr]
  refine update (P := fun x u => o x = u) acc ?_
  rintro _ ⟨⟩ x hx
  have before := dom (mem_dom_left hj' hx)
  rw [Heap.join_dom hj.1, Finset.mem_union] at before
  exact actor acc hp x (before.resolve_right (Heap.not_mem_right hj' hx))

open SchedulerRA (value agrees)

-- Same byte-to-number update as in MixedScheduler.
private theorem store_agrees (h : agrees m w) (a : Nat) (b : Byte) :
    agrees (writeMem m a [b]) (w.set a (value b)) := by
  intro x
  by_cases hx : x = a
  · subst x; simp [Heap.set_val, writeMem, entryByte]
  · have miss : entryByte a [b] x = none :=
      (RA.entry_none ..).mpr (by unfold RA.InSpan; simp; omega)
    simp [Heap.set_val, writeMem, miss, hx, h x]

theorem data_at {e : XEvent Nat} {σ : Scheduler Nat X} (inv : SourceAt root q w g D s)
    (eq : agrees m w) (acc : Accounts s g o) (node : SchedulerRA.Issue root q.pool e σ)
    (sc : SCStep m e m') : At root ⟨σ, q.known⟩ m' o := by
  cases node with
  | @read i a b κ here =>
    cases sc with
    | load _ _ _ load =>
      have bytes : m a = some b := by cases ha : m a <;> simp_all [readMem]
      have hb : w.val a = some (value b) := by simp [eq a, bytes]
      refine base inv acc here ?_ (by rfl) inv.heap eq
      refine ⟨_, (Std.mt_step .read a _).trans ((Std.step_read _ _).trans ?_),
        Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      rw [hb]; rfl
  | @write i a b κ here =>
    cases sc
    have ok : a ∈ w.dom := by
      obtain ⟨arg, f, p, hp, e, _⟩ := inv.rel.corr.node here (fun h => nomatch h)
      change arg = (a, value b) at e
      subst arg
      obtain ⟨_, fit⟩ := inv.rel.whole
      let _ : SepAlg Piece := (inferInstance : NomSepAlg Nat Piece).toSepAlg
      obtain ⟨E, _, hj⟩ := BigJoin.take (L := Piece) fit.prod (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hp))
      rw [Cfg.part_thr_of hp] at hj
      have safe := (inv.rel.safe _ _ _ hp).unfold.base _ _ _ rfl E.1 w hj.1
      exact Std.write_ne_none (fun hn => safe.1 ((Std.mt_step .write (a, value b) w).trans hn))
    refine base inv acc here ?_ (by simp [ok]) ?_ (store_agrees eq a b)
    · exact ⟨_, (Std.mt_step .write (a, value b) _).trans ((Std.step_write _ _ _).trans (ite_eq_left ok)),
        Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    · apply Finset.Subset.trans _ inv.heap
      simpa [value, SSA.Val.supp_num, Heap.dom_subset_supp _ ok] using
        Heap.supp_set_subset w a (value b)

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
