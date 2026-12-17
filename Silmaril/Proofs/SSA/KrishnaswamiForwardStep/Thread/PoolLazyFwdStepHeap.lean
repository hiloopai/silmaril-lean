module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap.Defs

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

theorem proof_slotsTblEnv_eq {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {σ σ' : Cfg 𝔸 S W Fml X} (h : σ'.toTbl = σ.toTbl) :
    σ'.slots.filter (fun i => slotTblEnv i) = σ.slots.filter (fun i => slotTblEnv i) := by
  have hlk : σ'.lk = σ.lk := congrArg Tbl.lk h
  have hth : σ'.th = σ.th := congrArg Tbl.th h
  ext i
  simp only [Finset.mem_filter]
  cases i <;> simp [slotTblEnv, hlk, hth]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}

theorem proof_partTblEnv_eq {σ σ' : Cfg 𝔸 S W Fml X} (h : σ'.toTbl = σ.toTbl) (g : Part 𝔸 W Fml)
    (i : Slot 𝔸) (hi : slotTblEnv i = true) : σ'.part g i = σ.part g i := by
  have hlk : σ'.lk = σ.lk := congrArg Tbl.lk h
  have hth : σ'.th = σ.th := congrArg Tbl.th h
  cases i with
  | lock ℓ => simp only [Cfg.part, hlk]
  | ent a => simp only [Cfg.part, hth]
  | env => rfl
  | _ => simp [slotTblEnv] at hi

theorem proof_heapRel_change {σa σa' : Cfg 𝔸 S W Fml X} {σb σb' : Cfg 𝔸 S W Fml X'}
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
    (h : HeapRel σa ga σb gb) : HeapRel σa' ga σb' gb := by
  intro A hA er el h1 h2 k w hk
  set fa' := σa'.slots.filter fun i => slotTblEnv i
  set fb' := σb'.slots.filter fun i => slotTblEnv i
  set fa := σa.slots.filter fun i => slotTblEnv i
  set fb := σb.slots.filter fun i => slotTblEnv i
  let A₁ := A.filter (fun i => slotTblEnv i) ∪ C
  -- the slots outside `C`
  have hsetA : ∀ (f : Finset (Slot 𝔸)), (∀ i ∈ f, slotTblEnv i = true) →
      f \ A = (f \ A₁) ∪ ((f \ A) ∩ C) := by
    intro f hf
    ext i
    simp only [A₁, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hi, hiA⟩
      by_cases hiC : i ∈ C
      · exact Or.inr ⟨⟨hi, hiA⟩, hiC⟩
      · exact Or.inl ⟨hi, fun h => h.elim (fun h' => hiA h'.1) hiC⟩
    · rintro (⟨hi, hn⟩ | ⟨⟨hi, hiA⟩, -⟩)
      · exact ⟨hi, fun h => hn (Or.inl ⟨h, hf i hi⟩)⟩
      · exact ⟨hi, hiA⟩
  have hdisj : ∀ f : Finset (Slot 𝔸), Disjoint (f \ A₁) ((f \ A) ∩ C) := by
    intro f
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_union_right _ (Finset.mem_inter.1 hi').2)
  have htbl : ∀ (σ : Cfg 𝔸 S W Fml X), ∀ i ∈ σ.slots.filter (fun i => slotTblEnv i),
      slotTblEnv i = true := fun σ i hi => (Finset.mem_filter.1 hi).2
  have htbl' : ∀ (σ : Cfg 𝔸 S W Fml X'), ∀ i ∈ σ.slots.filter (fun i => slotTblEnv i),
      slotTblEnv i = true := fun σ i hi => (Finset.mem_filter.1 hi).2
  rw [hsetA fa' (htbl σa')] at h1
  rw [hsetA fb' (htbl' σb')] at h2
  obtain ⟨er₀, c₁, her₀, hc₁, hj₁⟩ := BigJoin.split (hdisj fa') h1
  obtain ⟨el₀, c₂, hel₀, hc₂, hj₂⟩ := BigJoin.split (hdisj fb') h2
  -- the two parts at `C` are the same
  have hCs : (fa' \ A) ∩ C = (fb' \ A) ∩ C := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hi, hiA⟩, hiC⟩; exact ⟨⟨(hsC i hiC).1 hi, hiA⟩, hiC⟩
    · rintro ⟨⟨hi, hiA⟩, hiC⟩; exact ⟨⟨(hsC i hiC).2 hi, hiA⟩, hiC⟩
  rw [hCs] at hc₁
  have hc : c₁ = c₂ := (hc₁.congr fun i hi => (hC i (Finset.mem_inter.1 hi).2).1).func hc₂
  subst hc
  -- the slots outside `C` are those before
  have hfa : fa' \ A₁ = fa \ A₁ := by
    ext i
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hi, hn⟩
      exact ⟨(hsa i fun h => hn (Finset.mem_union_right _ h)).1 hi, hn⟩
    · rintro ⟨hi, hn⟩
      exact ⟨(hsa i fun h => hn (Finset.mem_union_right _ h)).2 hi, hn⟩
  have hfb : fb' \ A₁ = fb \ A₁ := by
    ext i
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hi, hn⟩
      exact ⟨(hsb i fun h => hn (Finset.mem_union_right _ h)).1 hi, hn⟩
    · rintro ⟨hi, hn⟩
      exact ⟨(hsb i fun h => hn (Finset.mem_union_right _ h)).2 hi, hn⟩
  rw [hfa] at her₀
  rw [hfb] at hel₀
  have her₀' : BigJoin (σa.part ga) (fa \ A₁) er₀ := her₀.congr fun i hi => by
    have hi' := Finset.mem_sdiff.1 hi
    exact hpa i (fun h => hi'.2 (Finset.mem_union_right _ h)) (Finset.mem_filter.1 hi'.1).2
  have hel₀' : BigJoin (σb.part gb) (fb \ A₁) el₀ := hel₀.congr fun i hi => by
    have hi' := Finset.mem_sdiff.1 hi
    exact hpb i (fun h => hi'.2 (Finset.mem_union_right _ h)) (Finset.mem_filter.1 hi'.1).2
  -- the clause before, with `C` left out
  have hA₁ : ∀ i ∈ A₁, σa.part ga i = σb.part gb i := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨hiA, hit⟩ := Finset.mem_filter.1 hi
      by_cases hiC : i ∈ C
      · exact (hC i hiC).2
      · rw [← hpa i hiC hit, ← hpb i hiC hit]; exact hA i hiA
    · exact (hC i hi).2
  -- `k · (er₀ · c) = w`: `(k · c) · er₀ = w`, so `(k · c) · el₀` is defined
  obtain ⟨kc, hkc, hkcw⟩ := join_assoc' hk (join_comm hj₁.1)
  obtain ⟨w', hw'⟩ := h A₁ hA₁ er₀ el₀ her₀' hel₀' kc w hkcw
  obtain ⟨u, hu, hku⟩ := join_assoc hkc hw'
  obtain rfl := join_func hu (join_comm hj₂.1)
  exact ⟨w', hku⟩

theorem proof_shown_start {Y Q : Type u} (g : Part 𝔸 W Fml) (o : Q) (sn : Finset 𝔸) :
    (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y g o sn : LzSt 𝔸 S W Fml Y Q)) = g :=
  SSA.Ve2a996fe.SC.Pool.LzSt.shown_start g o sn

theorem proof_fwd_heap_congr {σa σa' : Cfg 𝔸 S W Fml X} {σb σb' : Cfg 𝔸 S W Fml X'}
    {ga gb : Part 𝔸 W Fml} (ha : σa'.toTbl = σa.toTbl) (hb : σb'.toTbl = σb.toTbl)
    (h : HeapRel σa ga σb gb) : HeapRel σa' ga σb' gb :=
  proof_heapRel_change ∅ (fun i _ => by rw [proof_slotsTblEnv_eq ha]) (fun i _ => by rw [proof_slotsTblEnv_eq hb])
    (fun i hi => absurd hi (Finset.notMem_empty i))
    (fun i _ hi => proof_partTblEnv_eq ha ga i hi) (fun i _ hi => proof_partTblEnv_eq hb gb i hi)
    (fun i hi => absurd hi (Finset.notMem_empty i)) h

end

end SSA.V15c66f83.SC.Pool
