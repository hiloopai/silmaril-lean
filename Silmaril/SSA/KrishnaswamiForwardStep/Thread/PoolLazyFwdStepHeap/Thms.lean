module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepHeap.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}

omit [Infinite 𝔸] in
/-- The slots of the table and of the environment depend on the table only. -/
theorem slotsTblEnv_eq {σ σ' : Cfg 𝔸 S W Fml X} (h : σ'.toTbl = σ.toTbl) :
    σ'.slots.filter (fun i => slotTblEnv i) = σ.slots.filter (fun i => slotTblEnv i) :=
  proof_slotsTblEnv_eq h

/-- And so do their parts. -/
theorem partTblEnv_eq {σ σ' : Cfg 𝔸 S W Fml X} (h : σ'.toTbl = σ.toTbl) (g : Part 𝔸 W Fml)
    (i : Slot 𝔸) (hi : slotTblEnv i = true) : σ'.part g i = σ.part g i :=
  proof_partTblEnv_eq h g i hi

/-- **The clause `heap` is kept by a change at a set `C` of slots at which the two sides have the
same part before and after.**  Outside `C` the slots of the table and of the environment, and their
parts, stay on each side; at `C` the two sides are in or out of the slots together. -/
theorem heapRel_change {σa σa' : Cfg 𝔸 S W Fml X} {σb σb' : Cfg 𝔸 S W Fml X'}
    {ga gb : Part 𝔸 W Fml} (C : Finset (Slot 𝔸))
    (hsa : ∀ i ∉ C, i ∈ σa'.slots.filter (fun i => slotTblEnv i) ↔
      i ∈ σa.slots.filter (fun i => slotTblEnv i))
    (hsb : ∀ i ∉ C, i ∈ σb'.slots.filter (fun i => slotTblEnv i) ↔
      i ∈ σb.slots.filter (fun i => slotTblEnv i))
    (hsC : ∀ i ∈ C, i ∈ σa'.slots.filter (fun i => slotTblEnv i) ↔
      i ∈ σb'.slots.filter (fun i => slotTblEnv i))
    (hpa : ∀ i ∉ C, slotTblEnv i = true → σa'.part ga i = σa.part ga i)
    (hpb : ∀ i ∉ C, slotTblEnv i = true → σb'.part gb i = σb.part gb i)
    (hC : ∀ i ∈ C, σa'.part ga i = σb'.part gb i ∧ σa.part ga i = σb.part gb i)
    (h : HeapRel σa ga σb gb) : HeapRel σa' ga σb' gb :=
  proof_heapRel_change C hsa hsb hsC hpa hpb hC h

/-- The part that the state of a rest layer shows at the state with no thread of the rest. -/
theorem shown_start {Y Q : Type u} (g : Part 𝔸 W Fml) (o : Q) (sn : Finset 𝔸) :
    (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y g o sn : LzSt 𝔸 S W Fml Y Q)) = g :=
  proof_shown_start g o sn

/-- **The clause `heap` depends on the two pools only through their tables.** -/
theorem fwd_heap_congr {σa σa' : Cfg 𝔸 S W Fml X} {σb σb' : Cfg 𝔸 S W Fml X'}
    {ga gb : Part 𝔸 W Fml} (ha : σa'.toTbl = σa.toTbl) (hb : σb'.toTbl = σb.toTbl)
    (h : HeapRel σa ga σb gb) : HeapRel σa' ga σb' gb :=
  proof_fwd_heap_congr ha hb h

end

end SSA.V15c66f83.SC.Pool
