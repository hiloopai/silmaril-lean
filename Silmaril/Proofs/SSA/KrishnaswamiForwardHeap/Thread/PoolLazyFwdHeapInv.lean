module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA.Thms
import all Silmaril.Proofs.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdHeapInv.lean
   Revision 30ccd958f37d44b101d9d423e986ba6e81917c83. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V30ccd958.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg
open _root_.SSA.V0ec8184a.SC.Pool (FwdAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdHeapInv (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (G : Finset 𝔸) (F : E.Q → Prop) : FwdHeapInv (Z := Z) (Zr := Zr) M sem E own G F := by
  classical
  intro hV hownEq hownSupp pre gh D x σa σl ρa ga hP hPool hTbl hnil hInv
    hga A hAg er el her hel h z hj
  set ρ := bdPerm pre with hρ
  set gL := (SSA.SC.Pool.Env.liberal M sem E F).part x.env with hgL
  -- the fields of `BackInv` that the proof uses, read at `x`
  have prodOk : BigJoin (x.pool.part gL) x.pool.slots x.prod := hInv.prodOk
  have libFix : ∃ s : Finset 𝔸, G ⊆ s ∧ Supports (↑s : Set 𝔸) (LibSt.noFree x.env) ∧ s ⊆ x.seen ∧
      Disjoint s x.wait := hInv.libFix
  have ownWait : Disjoint (x.pool.lk.dom ∪ x.pool.th.dom) x.wait := hInv.ownWait
  have seenPool : Supports (↑x.seen : Set 𝔸) x.pool := hInv.seenPool
  have seenProd : Supports (↑x.seen : Set 𝔸) x.prod := hInv.seenProd
  have noOwn : Disjoint (own x.prod.1) x.wait := hInv.noOwn
  have parkHeap : x.park.1 = emp := hInv.parkHeap
  have privApart : Disjoint x.priv (σl.lk.dom ∪ σl.th.dom) := hInv.privApart
  have cpLk : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv →
      σl.lk.val ℓ = some (R, .held) := hInv.cpLk
  have deadLk : ∀ ℓ ∈ x.park.2.2.1.dom, ℓ ∉ x.pool.lk.dom ∧ ∃ R, σl.lk.val ℓ = some (R, .held) :=
    hInv.deadLk
  have cpTh : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.pool.dom ∧ a ∉ x.pool.pool.dom ∧
      ∃ Q p, x.pool.th.val a = some (Q, .stopped p) ∧
        (σl.th.val a = none ∨ σl.th.val a = some (Q, .running)) := hInv.cpTh
  have deadTh : ∀ a ∈ x.park.2.1.dom, a ∉ x.pool.th.dom ∧ ∃ Q, σl.th.val a = some (Q, .running) :=
    hInv.deadTh
  clear hInv
  -- the permutation fixes the part of the liberal environment, and the names of the own table
  obtain ⟨s0, -, hs0, hs0seen, hs0w⟩ := libFix
  have hs0' : Supports (↑s0 : Set 𝔸) gL := lib_part_supports (o := (LibSt.noFree x.env)) hs0
  have hρgL : ρ • gL = gL := hP.fix_smul hs0' hs0seen hs0w
  have hTsupp := Tbl.supports_iff.1 (Cfg.supports_iff.1 seenPool).1
  have hfixL : ∀ ℓ ∈ x.pool.lk.dom, ρ ℓ = ℓ := fun ℓ hℓ =>
    hP.fix (FMap.dom_subset_of_supports hTsupp.1 hℓ)
      (Finset.disjoint_left.1 ownWait (Finset.mem_union_left _ hℓ))
  have hfixT : ∀ a ∈ x.pool.th.dom, ρ a = a := fun a ha =>
    hP.fix (FMap.dom_subset_of_supports hTsupp.2 ha)
      (Finset.disjoint_left.1 ownWait (Finset.mem_union_right _ ha))
  have hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·) :=
    FMap.smul_val_fix hfixL
  have hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·) :=
    FMap.smul_val_fix hfixT
  obtain ⟨r₀, ph, hr₀, hph, hrest'⟩ := hPool.rest
  have hr0 : (ρ • r₀).1 = ((ρ • x.pool).part gL .rest).1 := by
    show ρ • r₀.1 = ρ • x.pool.rest.1
    have := hr₀.1
    rw [parkHeap] at this
    rw [join_func this (join_emp _)]
  obtain ⟨rl, hrl⟩ : ∃ rl : 𝔸 → Prop, ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧
    (ℓ ∈ x.priv ∨ e0.2.isHeld = false) := ⟨_, fun _ => Iff.rfl⟩
  -- the places of the two sides
  set TA := ((σa.slots.filter fun i => slotTblEnv i) \ A).erase .env with hTA
  set TL := ((σl.slots.filter fun i => slotTblEnv i) \ A).erase .env with hTL
  set Fp := (x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σl.th.dom).image (fun a => ρ a)
    with hFp
  set ext : Finset (FRx 𝔸) := ({FRx.r0} ∪ Fp.image FRx.ph) ∪
    (ρa.slots.erase .rest).image FRx.rho with hext
  set tR : Finset (FRx 𝔸) := TA.image FRx.tbl ∪ (if Slot.env ∈ A then ∅ else ext) with htR
  set RS := (ρ • x.pool).slots.filter fun k => Slot.env ∉ A ∨ FUsed x.priv σl.th.dom rl k
    with hRS
  set sL : Finset (FLx 𝔸) := TL.image FLx.tbl ∪ RS.image FLx.rst with hsL
  set Fr : FRx 𝔸 → W := FRx.fam (fun i => (σa.part ga i).1) (fun i => (ρa.part gL i).1)
    (ρ • r₀).1 (fun a => ((ρ • x.pool).part gL (.ent a)).1) with hFr
  set Fl : FLx 𝔸 → W := FLx.fam (fun i => (σl.part (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) i).1)
    (fun i => ((ρ • x.pool).part gL i).1) with hFl
  have mem_tbl : ∀ k, k ∉ A → k ≠ .env → k ∈ σa.slots → slotTblEnv k = true → FRx.tbl k ∈ tR :=
    fun k h1 h2 h3 h4 => by
      simp only [tR, TA, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_filter]
      exact Or.inl ⟨k, ⟨h2, ⟨h3, h4⟩, h1⟩, rfl⟩
  have mem_rho : Slot.env ∉ A → ∀ k, k ≠ .rest → k ∈ ρa.slots → FRx.rho k ∈ tR :=
    fun hA k h1 h2 => by
      rw [htR, ite_eq_right hA]
      simp only [ext, Finset.mem_union, Finset.mem_image, Finset.mem_erase]
      exact Or.inr (Or.inr ⟨k, ⟨h1, h2⟩, rfl⟩)
  have mem_r0 : Slot.env ∉ A → FRx.r0 ∈ tR := fun hA => by
    rw [htR, ite_eq_right hA]
    simp [ext]
  have mem_ph : Slot.env ∉ A → ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.th.dom → FRx.ph a ∈ tR :=
    fun hA a ha h1 h2 => by
      rw [htR, ite_eq_right hA]
      simp only [ext, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl (Or.inr ⟨a, Finset.mem_image.2
        ⟨a, Finset.mem_filter.2 ⟨ha, h1, h2⟩, hfixT a ha⟩, rfl⟩))
  have mem_tblL : ∀ k, k ∉ A → k ≠ .env → k ∈ σl.slots → slotTblEnv k = true → FLx.tbl k ∈ sL :=
    fun k h1 h2 h3 h4 => by
      simp only [sL, TL, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_filter]
      exact Or.inl ⟨k, ⟨h2, ⟨h3, h4⟩, h1⟩, rfl⟩
  have mem_rst : ∀ k ∈ (ρ • x.pool).slots, (Slot.env ∉ A ∨ FUsed x.priv σl.th.dom rl k) →
      FLx.rst k ∈ sL := fun k h1 h2 => by
    simp only [sL, RS, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    exact Or.inr ⟨k, ⟨h1, h2⟩, rfl⟩
  -- the accounting
  have h1 : ∀ i ∈ sL, Fl i = emp ∨ (FLx.toR x.priv σl.th.dom i ∈ tR ∧
      FRx.toL x.priv x.pool.th.dom σl.th.dom rl (FLx.toR x.priv σl.th.dom i) = i ∧
      Fr (FLx.toR x.priv σl.th.dom i) = Fl i) := by
    intro i hi
    simp only [sL, TL, RS, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_sdiff,
      Finset.mem_filter] at hi
    rcases hi with ⟨k, ⟨hke, ⟨hks, hkt⟩, hkA⟩, rfl⟩ | ⟨k, ⟨hk, hkeep⟩, rfl⟩
    · exact fhi_tblL hTbl privApart cpLk deadLk cpTh deadTh hlk hth mem_tbl (fun _ => rfl)
        (fun _ => rfl) rl hrl k hkA hke hks hkt
    · exact fhi_rstL hPool hTbl privApart cpLk cpTh hlk hth hAg mem_tbl mem_rho mem_r0 mem_ph
        (fun _ => rfl) (fun _ => rfl) hr0 (fun _ => rfl) (fun _ => rfl) rl hrl k hk hkeep
  have h3 : ∀ j ∈ tR, Fr j = emp ∨
      (FRx.toL x.priv x.pool.th.dom σl.th.dom rl j ∈ sL ∧
        FLx.toR x.priv σl.th.dom (FRx.toL x.priv x.pool.th.dom σl.th.dom rl j) = j ∧
        Fr j = Fl (FRx.toL x.priv x.pool.th.dom σl.th.dom rl j)) := by
    intro j hj
    rw [htR, Finset.mem_union] at hj
    rcases hj with hj | hj
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
      simp only [TA, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter] at hk
      obtain ⟨hke, ⟨hks, hkt⟩, hkA⟩ := hk
      exact fhi_tblR hTbl hlk hth rl hrl mem_tblL mem_rst (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) k hkA hke hks hkt
    · by_cases hA : Slot.env ∈ A
      · rw [ite_eq_left hA] at hj
        exact absurd hj (Finset.notMem_empty _)
      · rw [ite_eq_right hA] at hj
        simp only [ext, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_erase] at hj
        rcases hj with (rfl | ⟨a, ha, rfl⟩) | ⟨k, ⟨hkr, hk⟩, rfl⟩
        · exact Or.inr ⟨mem_rst _ Cfg.rest_mem_slots (Or.inl hA), rfl, hr0⟩
        · rw [hFp, Finset.mem_image] at ha
          obtain ⟨b, hb, rfl⟩ := ha
          obtain ⟨hbR, hbp, hbs⟩ := Finset.mem_filter.1 hb
          rw [hfixT b hbR]
          have hbd : b ∈ (ρ • x.pool).th.dom := by
            rw [FMap.hdom, hth]
            obtain ⟨e0, he0⟩ := Option.ne_none_iff_exists'.1 ((x.pool.th.hdom b).1 hbR)
            rw [he0]
            exact Option.some_ne_none _
          have hc : ¬ (b ∈ x.priv ∨ b ∈ σl.th.dom) := by tauto
          refine Or.inr ⟨mem_rst _ (Cfg.ent_mem_slots.2 hbd) (Or.inl hA), ?_, rfl⟩
          simp [FRx.toL, FLx.toR, hc]
        · have hnl : ρa.lk = FMap.empty := congrArg Tbl.lk hnil
          have hnt : ρa.th = FMap.empty := congrArg Tbl.th hnil
          cases k with
          | thr t =>
            have hk' : Slot.thr t ∈ (ρ • x.pool).slots := by
              rw [Cfg.thr_mem_slots, ← hPool.pool]; exact Cfg.thr_mem_slots.1 hk
            refine Or.inr ⟨mem_rst _ hk' (Or.inl hA), rfl, ?_⟩
            show (ρa.part gL (.thr t)).1 = ((ρ • x.pool).part gL (.thr t)).1
            simp only [Cfg.part, hPool.pool]
          | tok t => exact Or.inl (Cfg.part_tok_fst _ _ t)
          | out t =>
            have hk' : Slot.out t ∈ (ρ • x.pool).slots := by
              rw [Cfg.out_mem_slots, ← hPool.out]; exact Cfg.out_mem_slots.1 hk
            refine Or.inr ⟨mem_rst _ hk' (Or.inl hA), rfl, ?_⟩
            show (ρa.part gL (.out t)).1 = ((ρ • x.pool).part gL (.out t)).1
            simp only [Cfg.part, hPool.out]
          | rest => exact absurd rfl hkr
          | env => exact Or.inr ⟨mem_rst _ Cfg.env_mem_slots (Or.inl hA), rfl, rfl⟩
          | lock ℓ =>
            have := Cfg.lock_mem_slots.1 hk
            rw [hnl] at this
            exact absurd this (Finset.notMem_empty _)
          | ent a =>
            have := Cfg.ent_mem_slots.1 hk
            rw [hnt] at this
            exact absurd this (Finset.notMem_empty _)
  -- the real side, as a product over `FRx`
  have hR : BigJoin Fr tR er.1 := by
    have her1 := bigJoin_fst her
    by_cases hA : Slot.env ∈ A
    · have hEq : (σa.slots.filter fun i => slotTblEnv i) \ A = TA := by
        rw [hTA, Finset.erase_eq_of_notMem]
        simp [hA]
      rw [hEq] at her1
      rw [htR, ite_eq_left hA, Finset.union_empty]
      exact her1.image FRx.tbl (fun _ _ _ _ h => FRx.tbl.inj h) Fr fun _ _ => rfl
    · have hmem : Slot.env ∈ (σa.slots.filter fun i => slotTblEnv i) \ A := by
        exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩, hA⟩
      obtain ⟨a1, ha1, hj1⟩ := her1.take hmem
      obtain ⟨a2, ha2, hj2⟩ := (bigJoin_fst hga).take Cfg.rest_mem_slots
      have hph' := bigJoin_fst (hph.smul ρ (φ := fun a => ρ a) (MulAction.injective ρ)
        (f' := fun a => (ρ • x.pool).part gL (.ent a)) fun a => by
          have := Cfg.part_smul ρ x.pool gL (.ent a)
          rw [hρgL] at this
          exact this)
      have hExt : BigJoin Fr ext ga.1 := by
        refine BigJoin.union ?_ (BigJoin.union ?_ (BigJoin.singleton Fr FRx.r0)
          (hph'.image FRx.ph (fun _ _ _ _ h => FRx.ph.inj h) Fr fun _ _ => rfl) hrest'.1)
          (ha2.image FRx.rho (fun _ _ _ _ h => FRx.rho.inj h) Fr fun _ _ => rfl) hj2
        · simp [Finset.disjoint_left]
        · simp
      rw [htR, ite_eq_right hA]
      refine BigJoin.union ?_ (ha1.image FRx.tbl (fun _ _ _ _ h => FRx.tbl.inj h) Fr
        fun _ _ => rfl) hExt (join_comm hj1)
      simp [ext, Finset.disjoint_left]
  -- the lazy side, read along the accounting
  have hL : BigJoin Fl sL er.1 := SSA.V35c1ddb8.BigJoin.transfer (FLx.toR x.priv σl.th.dom)
    (FRx.toL x.priv x.pool.th.dom σl.th.dom rl) h1 h3 hR
  obtain ⟨c1, c2, hc1, hc2, hc⟩ := hL.split (by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨k', -, h⟩ := Finset.mem_image.1 h2
    cases h)
  have hc1' : BigJoin (fun i => (σl.part (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) i).1) TL c1 :=
    SSA.V35c1ddb8.BigJoin.of_image FLx.tbl (fun _ _ _ _ h => FLx.tbl.inj h) (fun _ _ => rfl) hc1
  have hel1 := bigJoin_fst hel
  by_cases hA : Slot.env ∈ A
  · have hEq : (σl.slots.filter fun i => slotTblEnv i) \ A = TL := by
      rw [hTL, Finset.erase_eq_of_notMem]
      simp [hA]
    rw [hEq] at hel1
    have e1 : el.1 = c1 := hel1.func hc1'
    obtain ⟨w, hw, -⟩ := join_assoc' hj hc
    exact ⟨w, e1 ▸ hw⟩
  · have hRS' : RS = (ρ • x.pool).slots := Finset.filter_true_of_mem fun k _ => Or.inl hA
    have hpr := Cfg.prod_smul ρ prodOk
    rw [hρgL, ← Cfg.slots_smul] at hpr
    have e2 : c2 = ρ • x.prod.1 := by
      rw [hRS'] at hc2
      exact hc2.func ((bigJoin_fst hpr).image FLx.rst (fun _ _ _ _ h => FLx.rst.inj h) Fl
        fun _ _ => rfl)
    have hmem : Slot.env ∈ (σl.slots.filter fun i => slotTblEnv i) \ A := by
      exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩, hA⟩
    obtain ⟨b1, hb1, hjb⟩ := hel1.take hmem
    have e1 : b1 = c1 := hb1.func hc1'
    rw [e1] at hjb
    have hjb' : Join c1 x.prod.1 el.1 := join_comm hjb
    rw [e2] at hc
    obtain ⟨w, hw1, hw2⟩ := join_assoc' hj hc
    have hfixP : ∀ a ∈ own (ρ • x.prod.1), ρ⁻¹ a = a := by
      intro a ha
      rw [hownEq] at ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
      have hb' : ρ b = b := hP.fix (supp_fst_subset_part seenProd (hownSupp _ hb))
        (Finset.disjoint_left.1 noOwn hb)
      show ρ⁻¹ (ρ b) = ρ b
      rw [hb']
      exact FinPerm.inv_apply_of_fixes hb'
    obtain ⟨z', hz'⟩ := hV w (ρ • x.prod.1) z ρ⁻¹ hw2 hfixP
    rw [inv_smul_smul] at hz'
    obtain ⟨bc, hbc, hz⟩ := join_assoc hw1 hz'
    have : bc = el.1 := join_func hbc hjb'
    exact ⟨z', this ▸ hz⟩

end

end SSA.V30ccd958.SC.Pool
