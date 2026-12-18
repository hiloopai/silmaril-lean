module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdEnvERestC.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdTok.Thms
import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem.Thms

/-! Independent extension of Neel Krishnaswami's *ssa-v2*, §4.15. -/

public section
universe u
namespace SSA.Pool.StageOccupied.Proofs
open Nom SepAlg
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open SSA.V15c66f83.SC.Pool
open SSA.V30ccd958.SC.Pool (FLx FRx FUsed fhi_tblL fhi_rstL fhi_tblR)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.Vf590ad4c.SC.Pool (FwdAt FwdAtW FwdMoveTo)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

open SSA.V4e6bef02.SC.Pool (RoundPool.part_eq)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
private theorem commonSlot {τz : Zr → Z} {σa : Cfg 𝔸 S W Fml Zr} {σl : Cfg 𝔸 S W Fml Z}
    (h : RoundPool τz σa σl) {i : Slot 𝔸} (hi : slotTblEnv i = false) :
    i ∈ σa.slots ↔ i ∈ σl.slots := by
  cases i with
  | thr t =>
    rw [Cfg.thr_mem_slots, Cfg.thr_mem_slots, FMap.mem_dom_iff, FMap.mem_dom_iff, h.pool]
    cases σa.pool.val t <;> simp
  | out t =>
    rw [Cfg.out_mem_slots, Cfg.out_mem_slots, FMap.mem_dom_iff, FMap.mem_dom_iff, h.out]
    cases σa.out.val t <;> simp
  | tok t => rw [Cfg.tok_mem_slots, Cfg.tok_mem_slots, h.tok]
  | rest => exact iff_of_true Cfg.rest_mem_slots Cfg.rest_mem_slots
  | lock _ | ent _ | env => cases hi

/-- Compare the heaps after removing the lower observer. The real frame
equals the join of the lazy round frame and the renamed lazy rest frame.
Adapted from Neel Krishnaswami’s proof of `fwdHeapInv` at 30ccd958.
Here the round includes its thread slots and both lower observer heaps
are empty. No separation-algebra cancellation is needed. -/
theorem frameSplit {Q : Type u} [MulAction (FinPerm 𝔸) Q]
    {own : W → Finset 𝔸} {G D : Finset 𝔸} {gh : BkGh 𝔸} {τz : Zr → Z}
    {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)}
    {σa : Cfg 𝔸 S W Fml Zr} {σl : Cfg 𝔸 S W Fml Z} {ρa : Cfg 𝔸 S W Fml Y}
    {lib ext ga gs ar al rr rlz : Part 𝔸 W Fml} {w : W}
    (round : RoundPool τz σa σl) (hP : Proph pre x)
    (hPool : BackPool (bdPerm pre) σl x ρa)
    (hTbl : BackTbl (bdPerm pre) ∅ σl x (ρa.withTbl σa.toTbl))
    (hnil : ρa.toTbl = Tbl.nil)
    (hInv : BackInv (Q := Q) sem own G gh D σl (LzSt.noFree x) lib ext)
    (rt : BigJoin (σa.part ga) (σa.slots.erase .env) ar)
    (lt : BigJoin (σl.part gs) (σl.slots.erase .env) al)
    (hga : BigJoin (ρa.part emp) ρa.slots rr)
    (hlz : BigJoin (x.pool.part emp) x.pool.slots rlz)
    (total : Join ar.1 rr.1 w) :
    Join al.1 (bdPerm pre • rlz.1) w := by
  classical
  set ρ := bdPerm pre with hρ
  let gL : Part 𝔸 W Fml := emp
  have hρgL : ρ • gL = gL := NomSepAlg.smul_emp _
  have ownWait : Disjoint (x.pool.lk.dom ∪ x.pool.th.dom) x.wait := hInv.ownWait
  have seenPool : Supports (↑x.seen : Set 𝔸) x.pool := hInv.seenPool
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

  let TA := σa.slots.erase .env
  let TL := σl.slots.erase .env
  set Fp := (x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σl.th.dom).image (fun a => ρ a)
    with hFp
  set ext : Finset (FRx 𝔸) := ({FRx.r0} ∪ Fp.image FRx.ph) ∪
    (ρa.slots.erase .rest).image FRx.rho with hext

  let tR := TA.image FRx.tbl ∪ ext
  let RS := (ρ • x.pool).slots
  set sL : Finset (FLx 𝔸) := TL.image FLx.tbl ∪ RS.image FLx.rst with hsL
  set Fr : FRx 𝔸 → W := FRx.fam (fun i => (σa.part ga i).1) (fun i => (ρa.part gL i).1)
    (ρ • r₀).1 (fun a => ((ρ • x.pool).part gL (.ent a)).1) with hFr
  set Fl : FLx 𝔸 → W := FLx.fam (fun i => (σl.part gs i).1)
    (fun i => ((ρ • x.pool).part gL i).1) with hFl

  let A : Finset (Slot 𝔸) := ∅
  have hAg : ∀ i ∈ A, σa.part ga i = σl.part gs i := fun i h => (Finset.notMem_empty i h).elim
  have tblR (k) (hne : k ≠ .env) (hk : k ∈ σa.slots) : FRx.tbl k ∈ tR :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hk⟩))
  have tblL (k) (hne : k ≠ .env) (hk : k ∈ σl.slots) : FLx.tbl k ∈ sL :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hk⟩))
  have mem_tbl : ∀ k, k ∉ A → k ≠ .env → k ∈ σa.slots → slotTblEnv k = true → FRx.tbl k ∈ tR :=
    fun k _ e m _ => tblR k e m
  have mem_tblL : ∀ k, k ∉ A → k ≠ .env → k ∈ σl.slots → slotTblEnv k = true → FLx.tbl k ∈ sL :=
    fun k _ e m _ => tblL k e m
  have mem_rst : ∀ k ∈ (ρ • x.pool).slots, (Slot.env ∉ A ∨ FUsed x.priv σl.th.dom rl k) →
      FLx.rst k ∈ sL := fun k h _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have mem_rho : Slot.env ∉ A → ∀ k, k ≠ .rest → k ∈ ρa.slots → FRx.rho k ∈ tR :=
    fun _ k e m => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨e, m⟩)))
  have mem_r0 : Slot.env ∉ A → FRx.r0 ∈ tR :=
    fun _ => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
  have mem_ph : Slot.env ∉ A → ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.th.dom → FRx.ph a ∈ tR := by
    intro _ a ha hp hs
    have hf : a ∈ Fp := Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hp, hs⟩, hfixT a ha⟩
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
  have plain (k : Slot 𝔸) (hk : slotTblEnv k = false) :
      FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl k) = FLx.tbl k := by
    cases k <;> first | rfl | cases hk
  have h1 : ∀ i ∈ sL, Fl i = emp ∨ (FLx.toR x.priv σl.th.dom i ∈ tR ∧
      FRx.toL x.priv x.pool.th.dom σl.th.dom rl (FLx.toR x.priv σl.th.dom i) = i ∧
      Fr (FLx.toR x.priv σl.th.dom i) = Fl i) := by
    intro i hi

    simp only [sL, TL, RS, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hi
    rcases hi with ⟨k, ⟨hke, hks⟩, rfl⟩ | ⟨k, hk, rfl⟩
    · cases hkt : slotTblEnv k
      · exact .inr ⟨tblR k hke ((commonSlot round hkt).mpr hks), plain k hkt,
          congrArg Prod.fst (SSA.V4e6bef02.SC.Pool.RoundPool.part_eq round ga gs hkt)⟩
      · exact fhi_tblL hTbl privApart cpLk deadLk cpTh deadTh hlk hth mem_tbl (fun _ => rfl)
          (fun _ => rfl) rl hrl k (Finset.notMem_empty _) hke hks hkt
    · exact fhi_rstL hPool hTbl privApart cpLk cpTh hlk hth hAg mem_tbl mem_rho mem_r0 mem_ph
        (fun _ => rfl) (fun _ => rfl) hr0 (fun _ => rfl) (fun _ => rfl) rl hrl k hk (.inl (Finset.notMem_empty _))
  have h3 : ∀ j ∈ tR, Fr j = emp ∨
      (FRx.toL x.priv x.pool.th.dom σl.th.dom rl j ∈ sL ∧
        FLx.toR x.priv σl.th.dom (FRx.toL x.priv x.pool.th.dom σl.th.dom rl j) = j ∧
        Fr j = Fl (FRx.toL x.priv x.pool.th.dom σl.th.dom rl j)) := by
    intro j hj

    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hke, hks⟩ := Finset.mem_erase.mp hk
      cases hkt : slotTblEnv k
      · rw [plain k hkt]
        exact .inr ⟨tblL k hke ((commonSlot round hkt).mp hks), rfl,
          congrArg Prod.fst (SSA.V4e6bef02.SC.Pool.RoundPool.part_eq round ga gs hkt)⟩
      · exact fhi_tblR hTbl hlk hth rl hrl mem_tblL mem_rst (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) k (Finset.notMem_empty _) hke hks hkt
    · have hA : Slot.env ∉ A := Finset.notMem_empty _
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
        change (if b ∈ x.priv ∨ b ∈ σl.th.dom then FRx.tbl (.ent b) else FRx.ph b) = FRx.ph b
        rw [ite_eq_right hc]
      · have hnl : ρa.lk = FMap.empty := congrArg Tbl.lk hnil
        have hnt : ρa.th = FMap.empty := congrArg Tbl.th hnil
        cases k with
        | thr t =>
          have hk' : Slot.thr t ∈ (ρ • x.pool).slots := by
            rw [Cfg.thr_mem_slots, ← hPool.pool]; exact Cfg.thr_mem_slots.1 hk
          refine Or.inr ⟨mem_rst _ hk' (Or.inl hA), rfl, ?_⟩
          show (ρa.part gL (.thr t)).1 = ((ρ • x.pool).part gL (.thr t)).1
          unfold Cfg.part
          rw [hPool.pool]
        | tok t => exact Or.inl (Cfg.part_tok_fst _ _ t)
        | out t =>
          have hk' : Slot.out t ∈ (ρ • x.pool).slots := by
            rw [Cfg.out_mem_slots, ← hPool.out]; exact Cfg.out_mem_slots.1 hk
          refine Or.inr ⟨mem_rst _ hk' (Or.inl hA), rfl, ?_⟩
          show (ρa.part gL (.out t)).1 = ((ρ • x.pool).part gL (.out t)).1
          unfold Cfg.part
          rw [hPool.out]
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

  have hR : BigJoin Fr tR w := by
    obtain ⟨a2, ha2, hj2⟩ := (bigJoin_fst hga).take Cfg.rest_mem_slots
    have hph' := bigJoin_fst (hph.smul ρ (φ := fun a => ρ a) (MulAction.injective ρ)
      (f' := fun a => (ρ • x.pool).part gL (.ent a)) fun a => by
        have := Cfg.part_smul ρ x.pool gL (.ent a)
        rw [hρgL] at this
        exact this)
    have hExt : BigJoin Fr ext rr.1 := by
      refine BigJoin.union ?_ (BigJoin.union ?_ (BigJoin.singleton Fr FRx.r0)
        (hph'.image FRx.ph (fun _ _ _ _ h => FRx.ph.inj h) Fr fun _ _ => rfl) hrest'.1)
        (ha2.image FRx.rho (fun _ _ _ _ h => FRx.rho.inj h) Fr fun _ _ => rfl) hj2
      · simp [Finset.disjoint_left]
      · simp

    refine BigJoin.union ?_ ((bigJoin_fst rt).image FRx.tbl (fun _ _ _ _ h => FRx.tbl.inj h) Fr
      fun _ _ => rfl) hExt total
    simp [ext, Finset.disjoint_left]
  have hL : BigJoin Fl sL w := SSA.V35c1ddb8.BigJoin.transfer (FLx.toR x.priv σl.th.dom)
    (FRx.toL x.priv x.pool.th.dom σl.th.dom rl) h1 h3 hR
  obtain ⟨c1, c2, hc1, hc2, hc⟩ := hL.split (by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨k', -, h⟩ := Finset.mem_image.1 h2
    cases h)

  have e1 : c1 = al.1 := hc1.func ((bigJoin_fst lt).image FLx.tbl
    (fun _ _ _ _ h => FLx.tbl.inj h) Fl fun _ _ => rfl)
  have hpr := Cfg.prod_smul ρ hlz
  rw [NomSepAlg.smul_emp, ← Cfg.slots_smul] at hpr
  have e2 : c2 = ρ • rlz.1 := hc2.func ((bigJoin_fst hpr).image FLx.rst
    (fun _ _ _ _ h => FLx.rst.inj h) Fl fun _ _ => rfl)
  rwa [e1, e2] at hc

end SSA.Pool.StageOccupied.Proofs
