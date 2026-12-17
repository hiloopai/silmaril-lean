module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdHeapInvA.lean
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

theorem proof_fhi_tblL {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q]
    {σl : Cfg 𝔸 S W Fml Z} {σa : Cfg 𝔸 S W Fml Zr} {ρa : Cfg 𝔸 S W Fml Y}
    {x : LzSt 𝔸 S W Fml Y Q} {ρ : FinPerm 𝔸} {ga gs : Part 𝔸 W Fml}
    (hTbl : BackTbl ρ ∅ σl x (ρa.withTbl σa.toTbl))
    (privApart : Disjoint x.priv (σl.lk.dom ∪ σl.th.dom))
    (cpLk : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv →
      σl.lk.val ℓ = some (R, .held))
    (deadLk : ∀ ℓ ∈ x.park.2.2.1.dom, ℓ ∉ x.pool.lk.dom ∧ ∃ R, σl.lk.val ℓ = some (R, .held))
    (cpTh : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.pool.dom ∧ a ∉ x.pool.pool.dom ∧
      ∃ Q p, x.pool.th.val a = some (Q, .stopped p) ∧
        (σl.th.val a = none ∨ σl.th.val a = some (Q, .running)))
    (deadTh : ∀ a ∈ x.park.2.1.dom, a ∉ x.pool.th.dom ∧ ∃ Q, σl.th.val a = some (Q, .running))
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {A : Finset (Slot 𝔸)} {T : Finset (FRx 𝔸)} {Fr : FRx 𝔸 → W} {Fl : FLx 𝔸 → W}
    (mem_tbl : ∀ k, k ∉ A → k ≠ .env → k ∈ σa.slots → slotTblEnv k = true → FRx.tbl k ∈ T)
    (hFrt : ∀ i, Fr (.tbl i) = (σa.part ga i).1) (hFlt : ∀ i, Fl (.tbl i) = (σl.part gs i).1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (k : Slot 𝔸) (hkA : k ∉ A) (hke : k ≠ .env) (hks : k ∈ σl.slots)
    (hkt : slotTblEnv k = true) :
    Fl (.tbl k) = emp ∨ (FLx.toR x.priv σl.th.dom (.tbl k) ∈ T ∧
      FRx.toL x.priv x.pool.th.dom σl.th.dom rl (FLx.toR x.priv σl.th.dom (.tbl k)) = .tbl k ∧
      Fr (FLx.toR x.priv σl.th.dom (.tbl k)) = Fl (.tbl k)) := by
  cases k with
  | lock ℓ =>
    have hℓ := Cfg.lock_mem_slots.1 hks
    obtain ⟨⟨Rf, el⟩, hel⟩ := Option.ne_none_iff_exists'.1 ((σl.lk.hdom ℓ).1 hℓ)
    have hpv : ℓ ∉ x.priv := fun h =>
      Finset.disjoint_left.1 privApart h (Finset.mem_union_left _ hℓ)
    have hTl : σa.lk.val ℓ = _ := hTbl.lk ℓ
    rw [hlk] at hTl
    suffices key : Fl (.tbl (.lock ℓ)) = emp ∨ (¬ rl ℓ ∧ σa.lk.val ℓ = σl.lk.val ℓ) by
      rcases key with h | ⟨hr, heq⟩
      · exact Or.inl h
      · refine Or.inr ⟨mem_tbl _ hkA hke
          (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some (heq.trans hel))) hkt,
          by simp [FLx.toR, FRx.toL, hr], ?_⟩
        show Fr (.tbl (.lock ℓ)) = _
        rw [hFrt, hFlt]
        simp only [Cfg.part, heq]
    rw [hFlt]
    cases hRl : x.pool.lk.val ℓ with
    | none =>
      rw [hRl] at hTl
      by_cases hpk : ℓ ∈ x.park.2.2.1.dom
      · left
        obtain ⟨-, R', hR'⟩ := deadLk ℓ hpk
        simp only [Cfg.part, hR']
        rfl
      · right
        refine ⟨fun h => ?_, ?_⟩
        · obtain ⟨e0, he0, -⟩ := (hrl ℓ).1 h
          rw [hRl] at he0
          cases he0
        · simpa [hpk] using hTl
    | some e0 =>
      obtain ⟨R0, el0⟩ := e0
      cases el0 with
      | free r =>
        left
        have := cpLk ℓ R0 r hRl hpv
        simp only [Cfg.part, this]
        rfl
      | held =>
        right
        rw [hRl] at hTl
        refine ⟨fun h => ?_, ?_⟩
        · obtain ⟨e0, he0, hc⟩ := (hrl ℓ).1 h
          rw [hRl] at he0
          cases he0
          simp [hpv, LockE.isHeld] at hc
        · simpa [hpv, LockE.isHeld] using hTl
  | ent a =>
    have ha := Cfg.ent_mem_slots.1 hks
    obtain ⟨⟨Qf, et⟩, het⟩ := Option.ne_none_iff_exists'.1 ((σl.th.hdom a).1 ha)
    have hpv : a ∉ x.priv := fun h =>
      Finset.disjoint_left.1 privApart h (Finset.mem_union_right _ ha)
    suffices key : Fl (.tbl (.ent a)) = emp ∨ (a ∉ x.pool.th.dom ∧ σa.th.val a = σl.th.val a) by
      rcases key with h | ⟨hR, heq⟩
      · exact Or.inl h
      · refine Or.inr ⟨mem_tbl _ hkA hke
          (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some (heq.trans het))) hkt,
          by simp [FLx.toR, FRx.toL, hR], ?_⟩
        show Fr (.tbl (.ent a)) = _
        rw [hFrt, hFlt]
        simp only [Cfg.part, heq]
    rw [hFlt]
    by_cases hRa : a ∈ x.pool.th.dom
    · left
      obtain ⟨-, -, Q, p, -, hσa⟩ := cpTh a hRa hpv
      rcases hσa with h | h
      · rw [h] at het; cases het
      · simp only [Cfg.part, h]
        rfl
    · by_cases hpk : a ∈ x.park.2.1.dom
      · left
        obtain ⟨-, Q, hQ⟩ := deadTh a hpk
        simp only [Cfg.part, hQ]
        rfl
      · right
        refine ⟨hRa, ?_⟩
        have hRa' : a ∉ (ρ • x.pool).th.dom := fun h => hRa (by
          rw [FMap.hdom] at h ⊢
          rw [hth] at h
          exact fun h' => h (by rw [h']; rfl))
        have hTa : σa.th.val a = _ := hTbl.th a
        rw [ite_eq_right hRa', ite_eq_right (by simp [hpk])] at hTa
        exact hTa
  | thr t => simp [slotTblEnv] at hkt
  | tok t => simp [slotTblEnv] at hkt
  | out t => simp [slotTblEnv] at hkt
  | rest => simp [slotTblEnv] at hkt
  | env => exact absurd rfl hke

theorem proof_fhi_rstL {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q]
    {σl : Cfg 𝔸 S W Fml Z} {σa : Cfg 𝔸 S W Fml Zr} {ρa : Cfg 𝔸 S W Fml Y}
    {x : LzSt 𝔸 S W Fml Y Q} {ρ : FinPerm 𝔸} {gL ga gs : Part 𝔸 W Fml}
    (hPool : BackPool ρ σl x ρa) (hTbl : BackTbl ρ ∅ σl x (ρa.withTbl σa.toTbl))
    (privApart : Disjoint x.priv (σl.lk.dom ∪ σl.th.dom))
    (cpLk : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv →
      σl.lk.val ℓ = some (R, .held))
    (cpTh : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.pool.dom ∧ a ∉ x.pool.pool.dom ∧
      ∃ Q p, x.pool.th.val a = some (Q, .stopped p) ∧
        (σl.th.val a = none ∨ σl.th.val a = some (Q, .running)))
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {A : Finset (Slot 𝔸)} {T : Finset (FRx 𝔸)} {Fr : FRx 𝔸 → W} {Fl : FLx 𝔸 → W}
    (hAg : ∀ i ∈ A, σa.part ga i = σl.part gs i)
    (mem_tbl : ∀ k, k ∉ A → k ≠ .env → k ∈ σa.slots → slotTblEnv k = true → FRx.tbl k ∈ T)
    (mem_rho : Slot.env ∉ A → ∀ k, k ≠ .rest → k ∈ ρa.slots → FRx.rho k ∈ T)
    (mem_r0 : Slot.env ∉ A → FRx.r0 ∈ T)
    (mem_ph : Slot.env ∉ A → ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.th.dom → FRx.ph a ∈ T)
    (hFrt : ∀ i, Fr (.tbl i) = (σa.part ga i).1) (hFrho : ∀ i, Fr (.rho i) = (ρa.part gL i).1)
    (hFr0 : Fr .r0 = ((ρ • x.pool).part gL .rest).1)
    (hFph : ∀ a, Fr (.ph a) = ((ρ • x.pool).part gL (.ent a)).1)
    (hFlr : ∀ i, Fl (.rst i) = ((ρ • x.pool).part gL i).1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (k : Slot 𝔸) (hk : k ∈ (ρ • x.pool).slots)
    (hkeep : Slot.env ∉ A ∨ FUsed x.priv σl.th.dom rl k) :
    Fl (.rst k) = emp ∨ (FLx.toR x.priv σl.th.dom (.rst k) ∈ T ∧
      FRx.toL x.priv x.pool.th.dom σl.th.dom rl (FLx.toR x.priv σl.th.dom (.rst k)) = .rst k ∧
      Fr (FLx.toR x.priv σl.th.dom (.rst k)) = Fl (.rst k)) := by
  have hA0 : ¬ FUsed x.priv σl.th.dom rl k → Slot.env ∉ A := fun h => hkeep.resolve_right h
  cases k with
  | thr t =>
    have hA := hA0 (by simp [FUsed])
    refine Or.inr ⟨mem_rho hA _ (by simp)
      (by rw [Cfg.thr_mem_slots, hPool.pool]; exact Cfg.thr_mem_slots.1 hk), rfl, ?_⟩
    show Fr (.rho (.thr t)) = Fl (.rst (.thr t))
    rw [hFrho, hFlr]
    simp only [Cfg.part, hPool.pool]
  | tok t =>
    left
    rw [hFlr]
    exact Cfg.part_tok_fst _ _ t
  | out t =>
    have hA := hA0 (by simp [FUsed])
    refine Or.inr ⟨mem_rho hA _ (by simp)
      (by rw [Cfg.out_mem_slots, hPool.out]; exact Cfg.out_mem_slots.1 hk), rfl, ?_⟩
    show Fr (.rho (.out t)) = Fl (.rst (.out t))
    rw [hFrho, hFlr]
    simp only [Cfg.part, hPool.out]
  | rest =>
    have hA := hA0 (by simp [FUsed])
    refine Or.inr ⟨mem_r0 hA, rfl, ?_⟩
    show Fr .r0 = Fl (.rst .rest)
    rw [hFr0, hFlr]
  | env =>
    have hA := hA0 (by simp [FUsed])
    refine Or.inr ⟨mem_rho hA .env (by simp) Cfg.env_mem_slots, rfl, ?_⟩
    show Fr (.rho .env) = Fl (.rst .env)
    rw [hFrho, hFlr]
    rfl
  | lock ℓ =>
    have hℓ := Cfg.lock_mem_slots.1 hk
    rw [FMap.hdom, hlk] at hℓ
    obtain ⟨e0, he0⟩ : ∃ e0, x.pool.lk.val ℓ = some e0 :=
      Option.ne_none_iff_exists'.1 fun (h : x.pool.lk.val ℓ = none) => hℓ (by rw [h]; rfl)
    have hv : (ρ • x.pool).lk.val ℓ = some (ρ • e0) := by rw [hlk, he0]; rfl
    have hhe : (ρ • e0).2.isHeld = e0.2.isHeld := LockE.smul_isHeld ρ e0.2
    rw [hFlr]
    by_cases hc : ℓ ∈ x.priv ∨ e0.2.isHeld = false
    · have hc' : ℓ ∈ x.priv ∨ (ρ • e0).2.isHeld = false := by rwa [hhe]
      have hTl : σa.lk.val ℓ = _ := hTbl.lk ℓ
      rw [hv] at hTl
      simp only [hc', ite_true] at hTl
      have e : σa.part ga (.lock ℓ) = (ρ • x.pool).part gL (.lock ℓ) := by
        simp only [Cfg.part, hTl, hv]
      by_cases hAk : Slot.lock ℓ ∈ A
      · left
        have hσl : σl.part gs (.lock ℓ) = emp := by
          by_cases hp : ℓ ∈ x.priv
          · have : ℓ ∉ σl.lk.dom := fun h =>
              Finset.disjoint_left.1 privApart hp (Finset.mem_union_left _ h)
            simp only [Cfg.part, FMap.val_eq_none this]
            rfl
          · obtain ⟨R0, el0⟩ := e0
            cases el0 with
            | free r =>
              simp only [Cfg.part, cpLk ℓ R0 r he0 hp]
              rfl
            | held => simp [hp, LockE.isHeld] at hc
        rw [← e, hAg _ hAk, hσl]
        rfl
      · right
        refine ⟨mem_tbl _ hAk (by simp) (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hTl)) rfl,
          by simp [FLx.toR, FRx.toL, (hrl ℓ).2 ⟨e0, he0, hc⟩], ?_⟩
        show Fr (.tbl (.lock ℓ)) = _
        rw [hFrt, e]
    · left
      have hh : (ρ • e0).2.isHeld = true := by
        rw [hhe]; simpa using (not_or.1 hc).2
      simp only [Cfg.part, hv, Option.map_some, Option.getD_some, LockE.part_of_isHeld hh]
      rfl
  | ent a =>
    have ha' := Cfg.ent_mem_slots.1 hk
    have ha := ha'
    rw [FMap.hdom, hth] at ha
    obtain ⟨e0, he0⟩ : ∃ e0, x.pool.th.val a = some e0 :=
      Option.ne_none_iff_exists'.1 fun (h : x.pool.th.val a = none) => ha (by rw [h]; rfl)
    have hRa : a ∈ x.pool.th.dom := FMap.mem_dom_of_eq_some he0
    rw [hFlr]
    by_cases hc : a ∈ x.priv ∨ a ∈ σl.th.dom
    · have hTa : σa.th.val a = (ρ • x.pool).th.val a := by
        have h := hTbl.th a
        rw [ite_eq_left ha', ite_eq_left hc] at h
        exact h
      have e : σa.part ga (.ent a) = (ρ • x.pool).part gL (.ent a) := by
        simp only [Cfg.part, hTa]
      have hto : FLx.toR x.priv σl.th.dom (.rst (.ent a)) = .tbl (.ent a) := by
        simp [FLx.toR, hc]
      by_cases hAk : Slot.ent a ∈ A
      · left
        have hσl : σl.part gs (.ent a) = emp := by
          by_cases hp : a ∈ x.priv
          · have : a ∉ σl.th.dom := fun h =>
              Finset.disjoint_left.1 privApart hp (Finset.mem_union_right _ h)
            simp only [Cfg.part, FMap.val_eq_none this]
            rfl
          · have hd := hc.resolve_left hp
            obtain ⟨-, -, Q, p, -, hσa⟩ := cpTh a hRa hp
            rcases hσa with h | h
            · exact absurd h ((σl.th.hdom a).1 hd)
            · simp only [Cfg.part, h]
              rfl
        rw [← e, hAg _ hAk, hσl]
        rfl
      · right
        rw [hto]
        refine ⟨mem_tbl _ hAk (by simp) (Cfg.ent_mem_slots.2 ((σa.th.hdom a).2
          (hTa ▸ ((ρ • x.pool).th.hdom a).1 ha'))) rfl,
          by simp [FRx.toL, hc, hRa], ?_⟩
        rw [hFrt, e]
    · have hA := hA0 hc
      have hto : FLx.toR x.priv σl.th.dom (.rst (.ent a)) = .ph a := by
        simp [FLx.toR, hc]
      right
      rw [hto]
      exact ⟨mem_ph hA a hRa (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h)), rfl, hFph a⟩

theorem proof_fhi_tblR {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q]
    {σl : Cfg 𝔸 S W Fml Z} {σa : Cfg 𝔸 S W Fml Zr} {ρa : Cfg 𝔸 S W Fml Y}
    {x : LzSt 𝔸 S W Fml Y Q} {ρ : FinPerm 𝔸} {gL ga gs : Part 𝔸 W Fml}
    (hTbl : BackTbl ρ ∅ σl x (ρa.withTbl σa.toTbl))
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {A : Finset (Slot 𝔸)} {Sx : Finset (FLx 𝔸)} {Fr : FRx 𝔸 → W} {Fl : FLx 𝔸 → W}
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (mem_tblL : ∀ k, k ∉ A → k ≠ .env → k ∈ σl.slots → slotTblEnv k = true → FLx.tbl k ∈ Sx)
    (mem_rst : ∀ k ∈ (ρ • x.pool).slots, (Slot.env ∉ A ∨ FUsed x.priv σl.th.dom rl k) →
      FLx.rst k ∈ Sx)
    (hFrt : ∀ i, Fr (.tbl i) = (σa.part ga i).1) (hFlt : ∀ i, Fl (.tbl i) = (σl.part gs i).1)
    (hFlr : ∀ i, Fl (.rst i) = ((ρ • x.pool).part gL i).1)
    (k : Slot 𝔸) (hkA : k ∉ A) (hke : k ≠ .env) (hks : k ∈ σa.slots)
    (hkt : slotTblEnv k = true) :
    Fr (.tbl k) = emp ∨ (FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl k) ∈ Sx ∧
      FLx.toR x.priv σl.th.dom (FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl k)) = .tbl k ∧
      Fr (.tbl k) = Fl (FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl k))) := by
  cases k with
  | lock ℓ =>
    have hℓ := Cfg.lock_mem_slots.1 hks
    have hTl : σa.lk.val ℓ = _ := hTbl.lk ℓ
    rw [hlk] at hTl
    right
    by_cases hr : rl ℓ
    · obtain ⟨e0, he0, hc⟩ := (hrl ℓ).1 hr
      have hv : (ρ • x.pool).lk.val ℓ = some (ρ • e0) := by rw [hlk, he0]; rfl
      have hc' : ℓ ∈ x.priv ∨ (ρ • e0).2.isHeld = false := by
        rwa [show (ρ • e0).2.isHeld = e0.2.isHeld from LockE.smul_isHeld ρ e0.2]
      rw [he0] at hTl
      simp only [Option.map_some, hc', ite_true] at hTl
      have hto : FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl (.lock ℓ)) = .rst (.lock ℓ) := by
        simp [FRx.toL, hr]
      rw [hto]
      refine ⟨mem_rst _ (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hv)) (Or.inr hr), rfl, ?_⟩
      rw [hFrt, hFlr]
      simp only [Cfg.part, hTl, hv]
    · have key : σa.lk.val ℓ = σl.lk.val ℓ := by
        cases hRl : x.pool.lk.val ℓ with
        | none =>
          rw [hRl] at hTl
          simp only [Option.map_none] at hTl
          by_cases hc : ℓ ∈ (∅ : Finset 𝔸) ∨ ℓ ∈ x.park.2.2.1.dom
          · rw [ite_eq_left hc] at hTl
            exact absurd hTl ((σa.lk.hdom ℓ).1 hℓ)
          · rw [ite_eq_right hc] at hTl
            exact hTl
        | some e0 =>
          have hc : ¬ (ℓ ∈ x.priv ∨ e0.2.isHeld = false) := fun h => hr ((hrl ℓ).2 ⟨e0, hRl, h⟩)
          have hc' : ¬ (ℓ ∈ x.priv ∨ (ρ • e0).2.isHeld = false) := by
            rwa [show (ρ • e0).2.isHeld = e0.2.isHeld from LockE.smul_isHeld ρ e0.2]
          rw [hRl] at hTl
          simp only [Option.map_some, hc', ite_false] at hTl
          exact hTl
      have hto : FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl (.lock ℓ)) = .tbl (.lock ℓ) := by
        simp [FRx.toL, hr]
      rw [hto]
      refine ⟨mem_tblL _ hkA hke (Cfg.lock_mem_slots.2 ((σl.lk.hdom ℓ).2
        (key ▸ (σa.lk.hdom ℓ).1 hℓ))) hkt, rfl, ?_⟩
      rw [hFrt, hFlt]
      simp only [Cfg.part, key]
  | ent a =>
    have ha := Cfg.ent_mem_slots.1 hks
    have hTa : σa.th.val a = _ := hTbl.th a
    have hdom : a ∈ (ρ • x.pool).th.dom ↔ a ∈ x.pool.th.dom := by
      rw [FMap.hdom, FMap.hdom, hth]
      cases x.pool.th.val a <;> simp
    right
    by_cases hc : a ∈ x.pool.th.dom ∧ (a ∈ x.priv ∨ a ∈ σl.th.dom)
    · rw [ite_eq_left (hdom.2 hc.1), ite_eq_left hc.2] at hTa
      have hto : FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl (.ent a)) = .rst (.ent a) := by
        simp [FRx.toL, hc]
      rw [hto]
      refine ⟨mem_rst _ (Cfg.ent_mem_slots.2 (hdom.2 hc.1)) (Or.inr hc.2),
        by simp [FLx.toR, hc.2], ?_⟩
      rw [hFrt, hFlr]
      simp only [Cfg.part, hTa]
    · have key : σa.th.val a = σl.th.val a := by
        by_cases hR : a ∈ x.pool.th.dom
        · have h2 : ¬ (a ∈ x.priv ∨ a ∈ σl.th.dom) := fun h => hc ⟨hR, h⟩
          rw [ite_eq_left (hdom.2 hR), ite_eq_right h2] at hTa
          exact absurd hTa ((σa.th.hdom a).1 ha)
        · rw [ite_eq_right (fun h => hR (hdom.1 h))] at hTa
          by_cases h3 : a ∈ (∅ : Finset 𝔸) ∨ a ∈ x.park.2.1.dom
          · rw [ite_eq_left h3] at hTa
            exact absurd hTa ((σa.th.hdom a).1 ha)
          · rw [ite_eq_right h3] at hTa
            exact hTa
      have hto : FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl (.ent a)) = .tbl (.ent a) := by
        simp [FRx.toL, hc]
      rw [hto]
      refine ⟨mem_tblL _ hkA hke (Cfg.ent_mem_slots.2 ((σl.th.hdom a).2
        (key ▸ (σa.th.hdom a).1 ha))) hkt, rfl, ?_⟩
      rw [hFrt, hFlt]
      simp only [Cfg.part, key]
  | thr t => simp [slotTblEnv] at hkt
  | tok t => simp [slotTblEnv] at hkt
  | out t => simp [slotTblEnv] at hkt
  | rest => simp [slotTblEnv] at hkt
  | env => exact absurd rfl hke

end SSA.V30ccd958.SC.Pool
