module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFrameRun.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

theorem proof_bigJoin_shift_iff {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {F G : ι → L}
    {s : Finset ι} {i j : ι} {p pf f g gf x : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hFi : F i = pf) (hFj : F j = g) (hGi : G i = p) (hGj : G j = gf)
    (hFG : ∀ k, k ≠ i → k ≠ j → F k = G k) (hpf : Join p f pf) (hgf : Join g f gf) :
    BigJoin F s x ↔ BigJoin G s x := by
  constructor
  · intro hx
    obtain ⟨b, hb, h⟩ := bigJoin_shift hi hj hij hx (a := p) (fr := f) (by rw [hFi]; exact hpf)
    rw [hFj] at hb
    obtain rfl := join_func hgf hb
    refine h.congr fun k _ => ?_
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self, hGi]
    · rw [Function.update_of_ne hki]
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self, hGj]
      · rw [Function.update_of_ne hkj, hFG k hki hkj]
  · intro hx
    obtain ⟨b, hb, h⟩ :=
      bigJoin_shift hj hi (Ne.symm hij) hx (a := g) (fr := f) (by rw [hGj]; exact hgf)
    rw [hGi] at hb
    obtain rfl := join_func hpf hb
    refine h.congr fun k _ => ?_
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, hFj]
    · rw [Function.update_of_ne hkj]
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self, hFi]
      · rw [Function.update_of_ne hki, hFG k hki hkj]

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

namespace Cfg

variable (σ : Cfg 𝔸 S W Fml X)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_dropThr_setThr {s t : 𝔸} (h : t ≠ s) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : (σ.setThr t c p).dropThr s = (σ.dropThr s).setThr t c p := by
  simp [setThr, dropThr, fmap_erase_insert_comm _ h]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_putOut_comm {s t : 𝔸} (h : s ≠ t) (x y : X) (p p' : Part 𝔸 W Fml) :
    (σ.putOut s x p).putOut t y p' = (σ.putOut t y p').putOut s x p := by
  simp [putOut, fmap_insert_comm _ h]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_dropOut_putOut {s t : 𝔸} (h : t ≠ s) (x : X) (p : Part 𝔸 W Fml) :
    (σ.putOut t x p).dropOut s = (σ.dropOut s).putOut t x p := by
  simp [putOut, dropOut, fmap_erase_insert_comm _ h]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_dropOut_putOut_self (t : 𝔸) (x : X) (p : Part 𝔸 W Fml) :
    (σ.putOut t x p).dropOut t = σ.dropOut t := by
  simp [putOut, dropOut, fmap_erase_insert_self]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_ret_frame_eq (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (x : X) (p pf : Part 𝔸 W Fml) :
    ((σ.setThr t c pf).dropThr t).putOut t x pf = ((σ.dropThr t).putOut t x p).putOut t x pf := by
  simp [setThr, dropThr, putOut, fmap_erase_insert_self, FMap.insert_insert]

theorem proof_one_setThr (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p pf : Part 𝔸 W Fml) (o : Option Fml) :
    (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).setThr t c pf = Cfg.one T t c pf o := by
  simp [one, setThr, fmap_single_insert]

variable {σ}

theorem proof_prod_thr_iff {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p pf f g gf e : Part 𝔸 W Fml}
    {s : Finset (Slot 𝔸)} (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) (hts : Slot.thr t ∈ s) (hes : Slot.env ∈ s) :
    BigJoin ((σ.setThr t c pf).part g) s e ↔ BigJoin (σ.part gf) s e :=
  proof_bigJoin_shift_iff hts hes (by simp) (part_thr_of (FMap.val_insert_self _ _ _)) rfl
    (part_thr_of ht) rfl (fun k hk hke => by
      cases k with
      | thr a =>
        have hat : a ≠ t := fun h => hk (by rw [h])
        simp [part, setThr, hat]
      | env => exact (hke rfl).elim
      | _ => rfl) hpf hgf

theorem proof_prod_out_iff {t : 𝔸} {x : X} {p pf f g gf e : Part 𝔸 W Fml}
    {s : Finset (Slot 𝔸)} (ht : σ.out.val t = some (x, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) (hts : Slot.out t ∈ s) (hes : Slot.env ∈ s) :
    BigJoin ((σ.putOut t x pf).part g) s e ↔ BigJoin (σ.part gf) s e :=
  proof_bigJoin_shift_iff hts hes (by simp) (part_out_of (FMap.val_insert_self _ _ _)) rfl
    (part_out_of ht) rfl (fun k hk hke => by
      cases k with
      | out a =>
        have hat : a ≠ t := fun h => hk (by rw [h])
        simp [part, putOut, hat]
      | env => exact (hke rfl).elim
      | _ => rfl) hpf hgf

end Cfg

theorem proof_fitsAt_thr_iff {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf f g gf z : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) : FitsAt sem (σ.setThr t c pf) g z ↔ FitsAt sem σ gf z := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  have hsl : (σ.setThr t c pf).slots = σ.slots := by
    rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
  have hdom : (σ.setThr t c pf).pool.dom = σ.pool.dom := Finset.insert_eq_of_mem htm
  constructor
  · intro h
    exact ⟨(Cfg.proof_prod_thr_iff ht hpf hgf hts Cfg.env_mem_slots).1 (hsl ▸ h.prod), h.agree, h.good,
      hdom ▸ h.out⟩
  · intro h
    refine ⟨?_, h.agree, h.good, ?_⟩
    · rw [hsl]
      exact (Cfg.proof_prod_thr_iff ht hpf hgf hts Cfg.env_mem_slots).2 h.prod
    · rw [hdom]
      exact h.out

theorem proof_fitsAt_out_iff {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {x : X}
    {p pf f g gf z : Part 𝔸 W Fml} (ht : σ.out.val t = some (x, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) : FitsAt sem (σ.putOut t x pf) g z ↔ FitsAt sem σ gf z := by
  have htm : t ∈ σ.out.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.out t ∈ σ.slots := Cfg.out_mem_slots.2 htm
  have hsl : (σ.putOut t x pf).slots = σ.slots := by
    rw [Cfg.slots_putOut, Finset.insert_eq_of_mem hts]
  have hdom : (σ.putOut t x pf).out.dom = σ.out.dom := Finset.insert_eq_of_mem htm
  constructor
  · intro h
    exact ⟨(Cfg.proof_prod_out_iff ht hpf hgf hts Cfg.env_mem_slots).1 (hsl ▸ h.prod), h.agree, h.good,
      hdom ▸ h.out⟩
  · intro h
    refine ⟨?_, h.agree, h.good, ?_⟩
    · rw [hsl]
      exact (Cfg.proof_prod_out_iff ht hpf hgf hts Cfg.env_mem_slots).2 h.prod
    · rw [hdom]
      exact h.out

theorem FitsAt.proof_join_of_thr {σ : Cfg 𝔸 S W Fml X} {g z p f pf : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, pf))
    (hpf : Join p f pf) : ∃ gf, Join g f gf := by
  obtain ⟨b, hb, -⟩ := bigJoin_shift (i := Slot.thr t) (j := Slot.env)
    (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)) Cfg.env_mem_slots (by simp) hF.prod
    (a := p) (fr := f) (by rw [Cfg.part_thr_of ht]; exact hpf)
  exact ⟨b, hb⟩

theorem FitsAt.proof_join_of_out {σ : Cfg 𝔸 S W Fml X} {g z p f pf : Part 𝔸 W Fml} {t : 𝔸}
    {x : X} (hF : FitsAt sem σ g z) (ht : σ.out.val t = some (x, pf))
    (hpf : Join p f pf) : ∃ gf, Join g f gf := by
  obtain ⟨b, hb, -⟩ := bigJoin_shift (i := Slot.out t) (j := Slot.env)
    (Cfg.out_mem_slots.2 (FMap.mem_dom_of_eq_some ht)) Cfg.env_mem_slots (by simp) hF.prod
    (a := p) (fr := f) (by rw [Cfg.part_out_of ht]; exact hpf)
  exact ⟨b, hb⟩

theorem Move.proof_quiet_inv {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (h : Move sem σ g .quiet σ' g') : σ' = σ ∧ g'.2 = g.2 := by
  cases h with
  | quiet h => exact ⟨rfl, h⟩

theorem Move.proof_node_inv {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : Move sem σ g (.node l) σ' g') :
    ∃ T', EAct sem σ.toTbl g l T' g' ∧ Disjoint l.new (σ.pool.dom ∪ σ.out.dom) ∧
      σ' = σ.withTbl T' := by
  cases h with
  | node hact hn => exact ⟨_, hact, hn, rfl⟩

theorem Move.proof_cont_inv {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {s : 𝔸} {y : X}
    {r : Part 𝔸 W Fml} {o : Option Fml} (h : Move sem σ g (.cont s y r o) σ' g') :
    σ.out.val s = some (y, r) ∧ o = σ.tok.val s ∧
      (∃ r', Join r (σ.tokPart s) r' ∧ Join g r' g') ∧ σ' = (σ.dropOut s).dropTok s := by
  cases h with
  | cont ho hr hj => exact ⟨ho, rfl, ⟨_, hr, hj⟩, rfl⟩

theorem Move.proof_thr_down {σ τ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem (σ.setThr t c pf) g l τ' g') (ht : σ.pool.val t = some (c, p)) :
    ∃ σ', Move sem σ g l σ' g' ∧ τ' = σ'.setThr t c pf ∧ σ'.pool.val t = some (c, p) := by
  cases l with
  | quiet =>
    obtain ⟨rfl, hq⟩ := h.proof_quiet_inv
    exact ⟨σ, .quiet hq, rfl, ht⟩
  | node l₀ =>
    obtain ⟨T', hact, hn, rfl⟩ := h.proof_node_inv
    exact ⟨σ.withTbl T', .node hact (hn.mono_right
      (Finset.union_subset_union_left (Finset.subset_insert _ _))), rfl, ht⟩
  | cont s y r o =>
    obtain ⟨ho, rfl, ⟨r', hr, hj⟩, rfl⟩ := h.proof_cont_inv
    exact ⟨(σ.dropOut s).dropTok s, .cont ho hr hj, rfl, ht⟩

theorem Move.proof_thr_up {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g')
    (ht : σ.pool.val t = some (c, p)) (pf : Part 𝔸 W Fml) :
    Move sem (σ.setThr t c pf) g l (σ'.setThr t c pf) g' ∧ σ'.pool.val t = some (c, p) := by
  have hdom : (σ.setThr t c pf).pool.dom = σ.pool.dom :=
    Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)
  cases l with
  | quiet =>
    obtain ⟨rfl, hq⟩ := h.proof_quiet_inv
    exact ⟨.quiet hq, ht⟩
  | node l₀ =>
    obtain ⟨T', hact, hn, rfl⟩ := h.proof_node_inv
    refine ⟨Move.node (σ := σ.setThr t c pf) hact ?_, ht⟩
    rw [hdom]
    exact hn
  | cont s y r o =>
    obtain ⟨ho, rfl, ⟨r', hr, hj⟩, rfl⟩ := h.proof_cont_inv
    exact ⟨Move.cont (σ := σ.setThr t c pf) ho hr hj, ht⟩

theorem Move.proof_out_down {σ τ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {x : X}
    {p pf g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem (σ.putOut t x pf) g l τ' g') (ht : σ.out.val t = some (x, p))
    (hl : ∀ y r o, l ≠ .cont t y r o) :
    ∃ σ', Move sem σ g l σ' g' ∧ τ' = σ'.putOut t x pf ∧ σ'.out.val t = some (x, p) := by
  cases l with
  | quiet =>
    obtain ⟨rfl, hq⟩ := h.proof_quiet_inv
    exact ⟨σ, .quiet hq, rfl, ht⟩
  | node l₀ =>
    obtain ⟨T', hact, hn, rfl⟩ := h.proof_node_inv
    exact ⟨σ.withTbl T', .node hact (hn.mono_right
      (Finset.union_subset_union_right (Finset.subset_insert _ _))), rfl, ht⟩
  | cont s y r o =>
    obtain ⟨ho, rfl, ⟨r', hr, hj⟩, rfl⟩ := h.proof_cont_inv
    have hst : s ≠ t := fun e => hl y r _ (by rw [e])
    have ho' : σ.out.val s = some (y, r) := (FMap.val_insert_of_ne _ hst _).symm.trans ho
    exact ⟨(σ.dropOut s).dropTok s, .cont ho' hr hj,
      congrArg (fun ρ : Cfg 𝔸 S W Fml X => ρ.dropTok s)
        (Cfg.proof_dropOut_putOut σ (Ne.symm hst) x pf),
      (FMap.val_erase_of_ne _ (Ne.symm hst)).trans ht⟩

theorem Move.proof_out_up {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {x : X}
    {p g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g')
    (ht : σ.out.val t = some (x, p)) (pf : Part 𝔸 W Fml) (hl : ∀ y r o, l ≠ .cont t y r o) :
    Move sem (σ.putOut t x pf) g l (σ'.putOut t x pf) g' ∧ σ'.out.val t = some (x, p) := by
  have hdom : (σ.putOut t x pf).out.dom = σ.out.dom :=
    Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)
  cases l with
  | quiet =>
    obtain ⟨rfl, hq⟩ := h.proof_quiet_inv
    exact ⟨.quiet hq, ht⟩
  | node l₀ =>
    obtain ⟨T', hact, hn, rfl⟩ := h.proof_node_inv
    refine ⟨Move.node (σ := σ.putOut t x pf) hact ?_, ht⟩
    rw [hdom]
    exact hn
  | cont s y r o =>
    obtain ⟨ho, rfl, ⟨r', hr, hj⟩, rfl⟩ := h.proof_cont_inv
    have hst : s ≠ t := fun e => hl y r _ (by rw [e])
    have ho' : (σ.putOut t x pf).out.val s = some (y, r) :=
      (FMap.val_insert_of_ne _ hst _).trans ho
    refine ⟨?_, (FMap.val_erase_of_ne _ (Ne.symm hst)).trans ht⟩
    have e : ((σ.dropOut s).dropTok s).putOut t x pf = ((σ.putOut t x pf).dropOut s).dropTok s :=
      congrArg (fun ρ : Cfg 𝔸 S W Fml X => ρ.dropTok s)
        (Cfg.proof_dropOut_putOut σ (Ne.symm hst) x pf).symm
    rw [e]
    exact Move.cont ho' hr hj

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_carries_thr (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p pf : Part 𝔸 W Fml) :
    Carries (RThr (S := S) t c p pf) (· ≠ t) where
  tbl T h := ⟨by rw [h.1]; rfl, h.2⟩
  setThr c₁ p₁ h hs := ⟨by rw [h.1, Cfg.setThr_comm _ (Ne.symm hs)],
    (FMap.val_insert_of_ne _ (Ne.symm hs) _).trans h.2⟩
  dropThr h hs := ⟨by rw [h.1, Cfg.proof_dropThr_setThr _ (Ne.symm hs)],
    (FMap.val_erase_of_ne _ (Ne.symm hs)).trans h.2⟩
  putOut x p₁ h _ := ⟨by rw [h.1]; rfl, h.2⟩
  dropOut h _ := ⟨by rw [h.1]; rfl, h.2⟩
  setTok Q h _ := ⟨by rw [h.1]; rfl, h.2⟩
  dropTok h _ := ⟨by rw [h.1]; rfl, h.2⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_carries_out (t : 𝔸) (x : X) (p pf : Part 𝔸 W Fml) :
    Carries (ROut (S := S) t x p pf) (· ≠ t) where
  tbl T h := ⟨by rw [h.1]; rfl, h.2⟩
  setThr c₁ p₁ h _ := ⟨by rw [h.1]; rfl, h.2⟩
  dropThr h _ := ⟨by rw [h.1]; rfl, h.2⟩
  putOut y p₁ h hs := ⟨by rw [h.1, Cfg.proof_putOut_comm _ (Ne.symm hs)],
    (FMap.val_insert_of_ne _ (Ne.symm hs) _).trans h.2⟩
  dropOut h hs := ⟨by rw [h.1, Cfg.proof_dropOut_putOut _ (Ne.symm hs)],
    (FMap.val_erase_of_ne _ (Ne.symm hs)).trans h.2⟩
  setTok Q h _ := ⟨by rw [h.1]; rfl, h.2⟩
  dropTok h _ := ⟨by rw [h.1]; rfl, h.2⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_thr_down {σ τ' : Cfg 𝔸 S W Fml X} {t s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf f g gf : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem (σ.setThr t c pf) g s B N τ') (ht : σ.pool.val t = some (c, p))
    (hpf : Join p f pf) (hgf : Join g f gf) (hst : s ≠ t) :
    ∃ σ', Step M sem σ gf s B N σ' ∧ τ' = σ'.setThr t c pf ∧ σ'.pool.val t = some (c, p) := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  refine h.carry (R := RThr t c p pf) (τ := σ) (proof_carries_thr t c p pf) ⟨rfl, ht⟩ hst rfl
    (FMap.val_insert_of_ne _ hst _).symm rfl ?_ ?_ ?_
  · intro e he
    rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hts] at he
    exact (Cfg.proof_prod_thr_iff ht hpf hgf
      (Finset.mem_erase.2 ⟨fun e => hst (Slot.thr.inj e).symm, hts⟩)
      (Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩)).1 he
  · intro a _ _ hap hao _ _
    exact ⟨fun h => hap (Finset.mem_insert_of_mem h), hao,
      fun h => hap (h ▸ Finset.mem_insert_self _ _)⟩
  · intro c₁ p₁ r' _ hr
    exact ⟨r', hr, by rw [Cfg.proof_dropThr_setThr _ (Ne.symm hst)]; rfl,
      (FMap.val_erase_of_ne _ (Ne.symm hst)).trans ht⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_thr_up {σ σ' : Cfg 𝔸 S W Fml X} {t s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf f g gf : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem σ gf s B N σ') (ht : σ.pool.val t = some (c, p))
    (hpf : Join p f pf) (hgf : Join g f gf) (hst : s ≠ t) :
    Step M sem (σ.setThr t c pf) g s B N (σ'.setThr t c pf) ∧ σ'.pool.val t = some (c, p) := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  obtain ⟨τ', hs', rfl, ht'⟩ := h.carry (R := fun σ τ => RThr t c p pf τ σ)
    (τ := σ.setThr t c pf) (proof_carries_thr t c p pf).flip ⟨rfl, ht⟩ hst rfl
    (FMap.val_insert_of_ne _ hst _) rfl (by
      intro e he
      rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
      exact (Cfg.proof_prod_thr_iff ht hpf hgf
        (Finset.mem_erase.2 ⟨fun e => hst (Slot.thr.inj e).symm, hts⟩)
        (Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩)).2 he) (by
      intro a _ _ hap hao _ _
      have hat : a ≠ t := fun h => hap (h ▸ htm)
      exact ⟨fun h => (Finset.mem_insert.1 h).elim hat hap, hao, hat⟩) (by
      intro c₁ p₁ r' _ hr
      exact ⟨r', hr, by rw [Cfg.proof_dropThr_setThr _ (Ne.symm hst)]; rfl,
        (FMap.val_erase_of_ne _ (Ne.symm hst)).trans ht⟩)
  exact ⟨hs', ht'⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_out_down {σ τ' : Cfg 𝔸 S W Fml X} {t s : 𝔸} {x : X}
    {p pf f g gf : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem (σ.putOut t x pf) g s B N τ') (ht : σ.out.val t = some (x, p))
    (hpf : Join p f pf) (hgf : Join g f gf) (hst : s ≠ t) :
    ∃ σ', Step M sem σ gf s B N σ' ∧ τ' = σ'.putOut t x pf ∧ σ'.out.val t = some (x, p) := by
  have hts : Slot.out t ∈ σ.slots := Cfg.out_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  refine h.carry (R := ROut t x p pf) (τ := σ) (proof_carries_out t x p pf) ⟨rfl, ht⟩ hst rfl rfl rfl
    ?_ ?_ ?_
  · intro e he
    rw [Cfg.slots_putOut, Finset.insert_eq_of_mem hts] at he
    exact (Cfg.proof_prod_out_iff ht hpf hgf (Finset.mem_erase.2 ⟨by simp, hts⟩)
      (Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩)).1 he
  · intro a _ _ hap hao _ _
    exact ⟨hap, fun h => hao (Finset.mem_insert_of_mem h),
      fun h => hao (h ▸ Finset.mem_insert_self _ _)⟩
  · intro c₁ p₁ r' _ hr
    exact ⟨r', hr, rfl, ht⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_out_up {σ σ' : Cfg 𝔸 S W Fml X} {t s : 𝔸} {x : X}
    {p pf f g gf : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem σ gf s B N σ') (ht : σ.out.val t = some (x, p))
    (hpf : Join p f pf) (hgf : Join g f gf) (hst : s ≠ t) :
    Step M sem (σ.putOut t x pf) g s B N (σ'.putOut t x pf) ∧ σ'.out.val t = some (x, p) := by
  have htm : t ∈ σ.out.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.out t ∈ σ.slots := Cfg.out_mem_slots.2 htm
  obtain ⟨τ', hs', rfl, ht'⟩ := h.carry (R := fun σ τ => ROut t x p pf τ σ)
    (τ := σ.putOut t x pf) (proof_carries_out t x p pf).flip ⟨rfl, ht⟩ hst rfl rfl rfl (by
      intro e he
      rw [Cfg.slots_putOut, Finset.insert_eq_of_mem hts]
      exact (Cfg.proof_prod_out_iff ht hpf hgf (Finset.mem_erase.2 ⟨by simp, hts⟩)
        (Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩)).2 he) (by
      intro a _ _ hap hao _ _
      have hat : a ≠ t := fun h => hao (h ▸ htm)
      exact ⟨hap, fun h => (Finset.mem_insert.1 h).elim hat hao, hat⟩) (by
      intro c₁ p₁ r' _ hr
      exact ⟨r', hr, rfl, ht⟩)
  exact ⟨hs', ht'⟩

theorem Env.Named.proof_framed (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {t : 𝔸} {f : Part 𝔸 W Fml}
    (hN : E.Named G) (ht : t ∈ G) (hf : supp f ⊆ G) : (E.framed sem t f).Named G where
  part π hπ x := by
    obtain ⟨q, o⟩ := x
    cases o with
    | none => exact hN.part π hπ q
    | some g => rfl
  move π hπ x B N l acc x' hm := by
    have hfπ : π • f = f := smul_eq_of_fixes_supp fun a ha => hπ a (hf ha)
    have htπ : π⁻¹ t = t := by
      conv_lhs => rw [← hπ t ht]
      exact FinPerm.inv_apply_self π t
    have hm' : FrMove sem E t f x B N l acc x' := hm
    cases hm' with
    | @keep q q' B N l acc gf gf' hmE hj hne hok =>
      refine FrMove.keep (gf := π • gf) (gf' := π • gf') (hN.move π hπ _ _ _ _ _ _ hmE) ?_ ?_ ?_
      · rw [hN.part π hπ]
        have h1 := NomSepAlg.join_smul π hj
        rwa [hfπ] at h1
      · intro y r o e
        have e' : l = π⁻¹ • MvLbl.cont t y r o := by rw [← e, inv_smul_smul]
        refine hne (π⁻¹ • y) (π⁻¹ • r) (π⁻¹ • o) (e'.trans ?_)
        show MvLbl.cont (π⁻¹ t) (π⁻¹ • y) (π⁻¹ • r) (π⁻¹ • o) = _
        rw [htπ]
      · rw [hN.part π hπ, hN.part π hπ]
        exact hok.smul hsem π
    | @give q q' B N acc x gf p pf o hmE hj =>
      have h1 := hN.move π hπ _ _ _ _ _ _ hmE
      rw [MvLbl.smul_cont, hπ t ht] at h1
      have h2 := NomSepAlg.join_smul π hj
      rw [hfπ] at h2
      have h3 := FrMove.give (sem := sem) (gf := π • gf) h1 h2
      show FrMove sem E t f (π • q, some (π • gf)) _ _
        (MvLbl.cont (π t) (π • x) (π • p) (π • o)) acc (π • q', none)
      rw [hπ t ht]
      exact h3
    | @free q q' B N l acc hmE => exact FrMove.free (hN.move π hπ _ _ _ _ _ _ hmE)
  known x B N l acc x' hm := by
    have hm' : FrMove sem E t f x B N l acc x' := hm
    cases hm' with
    | keep hmE _ _ _ => exact hN.known _ _ _ _ _ _ hmE
    | give hmE _ => exact hN.known _ _ _ _ _ _ hmE
    | free hmE => exact hN.known _ _ _ _ _ _ hmE
  fresh x B N l acc x' hm := by
    have hm' : FrMove sem E t f x B N l acc x' := hm
    cases hm' with
    | keep hmE _ _ _ => exact hN.fresh _ _ _ _ _ _ hmE
    | give hmE _ => exact Finset.empty_subset _
    | free hmE => exact hN.fresh _ _ _ _ _ _ hmE
  made s x B N l acc x' hGs hx hm := by
    have hW' := part_W1 (Fml := Fml) hW
    have hnone : ∀ s' : Finset 𝔸, Supports (↑s' : Set 𝔸) (none : Option (Part 𝔸 W Fml)) :=
      fun _ _ _ => rfl
    have hm' : FrMove sem E t f x B N l acc x' := hm
    cases hm' with
    | @keep q q' B N l acc gf gf' hmE hj hne hok =>
      have hq : Supports (↑s : Set 𝔸) q := fun π hπ => congrArg Prod.fst (hx π hπ)
      obtain ⟨h1, h2⟩ := hN.made s q B N l acc q' hGs hq hmE
      have hs' : G ⊆ s ∪ B ∪ l.given :=
        hGs.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      refine ⟨supports_pair h1 fun π hπ => congrArg some (supports_iff_supp.2 ?_ π hπ), h2⟩
      rw [hW' _ _ _ hj]
      exact Finset.union_subset (hN.supp_part hs' h1) (hf.trans hs')
    | @give q q' B N acc x gf p pf o hmE hj =>
      have hq : Supports (↑s : Set 𝔸) q := fun π hπ => congrArg Prod.fst (hx π hπ)
      obtain ⟨h1, -⟩ := hN.made s q B N _ acc q' hGs hq hmE
      have hsub : s ∪ B ∪ (MvLbl.cont t x pf o : MvLbl 𝔸 W Fml X).given
          ⊆ s ∪ B ∪ (MvLbl.cont t x p o : MvLbl 𝔸 W Fml X).given := by
        intro a ha
        have e := hW' _ _ _ hj
        simp only [MvLbl.given, e, Finset.mem_union, Finset.mem_singleton] at ha ⊢
        have := @hf a
        have := @hGs a
        tauto
      exact ⟨supports_pair (h1.mono (Finset.coe_subset.2 hsub)) (hnone _),
        MvLbl.supports_iff.2 Finset.subset_union_right⟩
    | @free q q' B N l acc hmE =>
      have hq : Supports (↑s : Set 𝔸) q := fun π hπ => congrArg Prod.fst (hx π hπ)
      obtain ⟨h1, h2⟩ := hN.made s q B N l acc q' hGs hq hmE
      exact ⟨supports_pair h1 (hnone _), h2⟩

section Sims

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}

theorem FrRel.proof_atBot_iff {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : FrRel M sem E t f u v) : u.2.1.AtBot ↔ v.2.1.AtBot := by
  cases h with
  | @thr D σ q c p pf gf ht hpf hgf hsafe =>
    constructor
    · rintro ⟨a, r, ha⟩
      by_cases hat : a = t
      · subst hat
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((FMap.val_insert_self _ _ _).symm.trans ha))
        exact ⟨a, p, ht⟩
      · exact ⟨a, r, (FMap.val_insert_of_ne _ hat _).symm.trans ha⟩
    · rintro ⟨a, r, ha⟩
      by_cases hat : a = t
      · subst hat
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ha))
        exact ⟨a, pf, FMap.val_insert_self _ _ _⟩
      · exact ⟨a, r, (FMap.val_insert_of_ne _ hat _).trans ha⟩
  | out _ _ _ => exact Iff.rfl
  | done => exact Iff.rfl

theorem proof_frame_sim :
    Sys.Sim (sys M sem E) (sys M sem (E.framed sem t f)) (FrRel M sem E t f) where
  step := by
    rintro _ _ u' hR hstep
    cases hR with
    | @thr D σ q c p pf gf ht hpf hgf hsafe =>
      cases hstep with
      | @mk _ _ σf' _ s B N z hF hs hd =>
        have hF' : FitsAt sem σ gf z := (proof_fitsAt_thr_iff ht hpf hgf).1 hF
        by_cases hst : s = t
        · subst hst
          by_cases hret : ∃ x, c = Tree.ret x
          · obtain ⟨x, rfl⟩ := hret
            obtain ⟨rfl, rfl, rfl⟩ := hs.ret_inv (FMap.val_insert_self _ _ _)
            refine ⟨(D ∪ ∅ ∪ supp z.1, (σ.dropThr s).putOut s x p, (q, some gf)),
              EStep.mk (part := (E.framed sem s f).part) (q := (q, some gf)) hF' (Step.ret ht) hd,
              ?_⟩
            rw [Cfg.proof_ret_frame_eq σ s _ x p pf]
            exact FrRel.out (FMap.val_insert_self _ _ _) hpf hgf
          · have hret' : ∀ x, c ≠ Tree.ret x := fun x e => hret ⟨x, e⟩
            have hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ :=
              fun κ e => (hsafe.unfold.stop κ e).elim
            obtain ⟨σ', c', p', pf', hs', ht', hpf', rfl, hsafe'⟩ :=
              hs.unframe ht hpf hgf hF' hsafe (hd.mono_right Finset.subset_union_left) hret' hstop
            exact ⟨(_, σ', (q, some gf)),
              EStep.mk (part := (E.framed sem s f).part) (q := (q, some gf)) hF' hs' hd,
              FrRel.thr ht' hpf' hgf (SafeRet.mono hsafe' Finset.subset_union_left)⟩
        · obtain ⟨σ', hs', rfl, ht'⟩ := hs.proof_thr_down ht hpf hgf hst
          exact ⟨(_, σ', (q, some gf)),
            EStep.mk (part := (E.framed sem t f).part) (q := (q, some gf)) hF' hs' hd,
            FrRel.thr ht' hpf hgf (SafeRet.mono hsafe
              (Finset.subset_union_left.trans Finset.subset_union_left))⟩
    | @out D σ q x p pf gf ht hpf hgf =>
      cases hstep with
      | @mk _ _ σf' _ s B N z hF hs hd =>
        have hF' : FitsAt sem σ gf z := (proof_fitsAt_out_iff ht hpf hgf).1 hF
        have hst : s ≠ t := fun e =>
          Finset.disjoint_left.1 hF.out hs.mem_pool (e ▸ Finset.mem_insert_self _ _)
        obtain ⟨σ', hs', rfl, ht'⟩ := hs.proof_out_down ht hpf hgf hst
        exact ⟨(_, σ', (q, some gf)),
          EStep.mk (part := (E.framed sem t f).part) (q := (q, some gf)) hF' hs' hd,
          FrRel.out ht' hpf hgf⟩
    | done =>
      cases hstep with
      | mk hF hs hd =>
        exact ⟨_, EStep.mk (part := (E.framed sem t f).part) (q := (_, none)) hF hs hd, FrRel.done⟩
  move := by
    rintro _ _ acc u' hR hmove
    cases hR with
    | @thr D σ q c p pf gf ht hpf hgf hsafe =>
      cases hmove with
      | @mk _ _ σf' _ q' B N l z hF hm hmv hfit hd =>
        have hF' : FitsAt sem σ gf z := (proof_fitsAt_thr_iff ht hpf hgf).1 hF
        obtain ⟨σ', hmv', rfl, ht'⟩ := hmv.proof_thr_down ht
        obtain ⟨z', hfitz⟩ := hfit
        obtain ⟨gf', hgf'⟩ := hfitz.proof_join_of_thr (FMap.val_insert_self _ _ _) hpf
        have hl : ∀ y r o, l ≠ .cont t y r o := by
          rintro y r o rfl
          exact Finset.disjoint_left.1 hF.out (Finset.mem_insert_self _ _)
            (FMap.mem_dom_of_eq_some hmv.proof_cont_inv.1)
        exact ⟨acc, (_, σ', (q', some gf')),
          EMove.mk (part := (E.framed sem t f).part) (q := (q, some gf)) (q' := (q', some gf'))
            hF' (FrMove.keep hm hgf' hl hmv.ok) (hmv'.frame hgf hgf')
            ⟨z', (proof_fitsAt_thr_iff ht' hpf hgf').1 hfitz⟩ hd,
          fun h => h, FrRel.thr ht' hpf hgf' (SafeRet.mono hsafe
            (Finset.subset_union_left.trans Finset.subset_union_left))⟩
    | @out D σ q x p pf gf ht hpf hgf =>
      cases hmove with
      | @mk _ _ σf' _ q' B N l z hF hm hmv hfit hd =>
        have hF' : FitsAt sem σ gf z := (proof_fitsAt_out_iff ht hpf hgf).1 hF
        by_cases hl : ∃ y r o, l = .cont t y r o
        · obtain ⟨y, r, o, rfl⟩ := hl
          obtain ⟨ho, rfl, ⟨r', hr, hj⟩, rfl⟩ := hmv.proof_cont_inv
          obtain ⟨rfl, rfl⟩ :=
            Prod.mk.inj (Option.some.inj ((FMap.val_insert_self _ _ _).symm.trans ho))
          have hr' : Join pf (σ.tokPart t) r' := hr
          obtain ⟨p', hp', hp'f⟩ := join_xchg hpf hr'
          obtain ⟨x', hx', hj'⟩ := join_assoc' hj (join_comm hp'f)
          obtain rfl := join_func hgf hx'
          rw [Cfg.proof_dropOut_putOut_self] at hfit ⊢
          exact ⟨acc, (_, (σ.dropOut t).dropTok t, (q', none)),
            EMove.mk (part := (E.framed sem t f).part) (q := (q, some gf)) (q' := (q', none))
              hF' (FrMove.give hm hpf) (Move.cont ht hp' hj') hfit hd,
            fun h => h, FrRel.done⟩
        · have hl' : ∀ y r o, l ≠ .cont t y r o := fun y r o e => hl ⟨y, r, o, e⟩
          obtain ⟨σ', hmv', rfl, ht'⟩ := hmv.proof_out_down ht hl'
          obtain ⟨z', hfitz⟩ := hfit
          obtain ⟨gf', hgf'⟩ := hfitz.proof_join_of_out (FMap.val_insert_self _ _ _) hpf
          exact ⟨acc, (_, σ', (q', some gf')),
            EMove.mk (part := (E.framed sem t f).part) (q := (q, some gf)) (q' := (q', some gf'))
              hF' (FrMove.keep hm hgf' hl' hmv.ok) (hmv'.frame hgf hgf')
              ⟨z', (proof_fitsAt_out_iff ht' hpf hgf').1 hfitz⟩ hd,
            fun h => h, FrRel.out ht' hpf hgf'⟩
    | done =>
      cases hmove with
      | mk hF hm hmv hfit hd =>
        exact ⟨acc, _,
          EMove.mk (part := (E.framed sem t f).part) (q := (_, none)) (q' := (_, none))
            hF (FrMove.free hm) hmv hfit hd,
          fun h => h, FrRel.done⟩
  bot := fun _ _ hR hb => hR.proof_atBot_iff.1 hb

theorem proof_unframe_sim :
    Sys.Sim (sys M sem (E.framed sem t f)) (sys M sem E) (fun v u => FrRel M sem E t f u v) where
  step := by
    rintro _ _ v' hR hstep
    cases hR with
    | @thr D σ q c p pf gf ht hpf hgf hsafe =>
      cases hstep with
      | @mk _ _ σ' _ s B N z hF hs hd =>
        have hF₀ : FitsAt sem σ gf z := hF
        have hs₀ : Step M sem σ gf s B N σ' := hs
        have hFf : FitsAt sem (σ.setThr t c pf) (E.part q) z := (proof_fitsAt_thr_iff ht hpf hgf).2 hF₀
        by_cases hst : s = t
        · subst hst
          by_cases hret : ∃ x, c = Tree.ret x
          · obtain ⟨x, rfl⟩ := hret
            obtain ⟨rfl, rfl, rfl⟩ := hs₀.ret_inv ht
            refine ⟨(D ∪ ∅ ∪ supp z.1, ((σ.setThr s (Tree.ret x) pf).dropThr s).putOut s x pf, q),
              EStep.mk hFf (Step.ret (FMap.val_insert_self _ _ _)) hd, ?_⟩
            rw [Cfg.proof_ret_frame_eq σ s _ x p pf]
            exact FrRel.out (FMap.val_insert_self _ _ _) hpf hgf
          · have hret' : ∀ x, c ≠ Tree.ret x := fun x e => hret ⟨x, e⟩
            have hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ :=
              fun κ e => (hsafe.unfold.stop κ e).elim
            obtain ⟨c', p', pf', ht', hpf', hs'⟩ :=
              hs₀.frame_of_fits ⟨z, hF₀⟩ ht hpf hgf hret' hstop
            have hsafe' := hs₀.safe_self ht hF₀ hsafe (hd.mono_right Finset.subset_union_left)
              hret' hstop ht'
            exact ⟨(_, σ'.setThr s c' pf', q), EStep.mk hFf hs' hd,
              FrRel.thr ht' hpf' hgf (SafeRet.mono hsafe' Finset.subset_union_left)⟩
        · obtain ⟨hs', ht'⟩ := hs₀.proof_thr_up ht hpf hgf hst
          exact ⟨(_, σ'.setThr t c pf, q), EStep.mk hFf hs' hd,
            FrRel.thr ht' hpf hgf (SafeRet.mono hsafe
              (Finset.subset_union_left.trans Finset.subset_union_left))⟩
    | @out D σ q x p pf gf ht hpf hgf =>
      cases hstep with
      | @mk _ _ σ' _ s B N z hF hs hd =>
        have hF₀ : FitsAt sem σ gf z := hF
        have hs₀ : Step M sem σ gf s B N σ' := hs
        have hFf : FitsAt sem (σ.putOut t x pf) (E.part q) z := (proof_fitsAt_out_iff ht hpf hgf).2 hF₀
        have hst : s ≠ t := fun e =>
          Finset.disjoint_left.1 hF₀.out hs₀.mem_pool (e ▸ FMap.mem_dom_of_eq_some ht)
        obtain ⟨hs', ht'⟩ := hs₀.proof_out_up ht hpf hgf hst
        exact ⟨(_, σ'.putOut t x pf, q), EStep.mk hFf hs' hd, FrRel.out ht' hpf hgf⟩
    | done =>
      cases hstep with
      | mk hF hs hd => exact ⟨_, EStep.mk (part := E.part) hF hs hd, FrRel.done⟩
  move := by
    rintro _ _ acc v' hR hmove
    cases hR with
    | @thr D σ q c p pf gf ht hpf hgf hsafe =>
      cases hmove with
      | @mk _ _ σ' _ q'' B N l z hF hm hmv hfit hd =>
        have hF₀ : FitsAt sem σ gf z := hF
        have hFf : FitsAt sem (σ.setThr t c pf) (E.part q) z := (proof_fitsAt_thr_iff ht hpf hgf).2 hF₀
        have hm' : FrMove sem E t f (q, some gf) B N l acc q'' := hm
        cases hm' with
        | @keep _ q' _ _ _ _ _ gf' hmE hgf' hl hok =>
          have hmv₀ : Move sem σ gf l σ' gf' := hmv
          obtain ⟨hmv₁, ht'⟩ := (hmv₀.restrict hok hgf hgf').proof_thr_up ht pf
          obtain ⟨z', hfitz⟩ := hfit
          have hfitz₀ : FitsAt sem σ' gf' z' := hfitz
          exact ⟨acc, (_, σ'.setThr t c pf, q'),
            EMove.mk (part := E.part) hFf hmE hmv₁ ⟨z', (proof_fitsAt_thr_iff ht' hpf hgf').2 hfitz₀⟩ hd,
            fun h => h, FrRel.thr ht' hpf hgf' (SafeRet.mono hsafe
              (Finset.subset_union_left.trans Finset.subset_union_left))⟩
        | @give _ q' _ _ _ x₁ _ p₁ pf₁ o₁ hmE hpf₁ =>
          have hmv₀ : Move sem σ gf (.cont t x₁ p₁ o₁) σ' (E.part q') := hmv
          exact (Finset.disjoint_left.1 hF₀.out (FMap.mem_dom_of_eq_some ht)
            (FMap.mem_dom_of_eq_some hmv₀.proof_cont_inv.1)).elim
    | @out D σ q x p pf gf ht hpf hgf =>
      cases hmove with
      | @mk _ _ σ' _ q'' B N l z hF hm hmv hfit hd =>
        have hF₀ : FitsAt sem σ gf z := hF
        have hFf : FitsAt sem (σ.putOut t x pf) (E.part q) z := (proof_fitsAt_out_iff ht hpf hgf).2 hF₀
        have hm' : FrMove sem E t f (q, some gf) B N l acc q'' := hm
        cases hm' with
        | @keep _ q' _ _ _ _ _ gf' hmE hgf' hl hok =>
          have hmv₀ : Move sem σ gf l σ' gf' := hmv
          obtain ⟨hmv₁, ht'⟩ := (hmv₀.restrict hok hgf hgf').proof_out_up ht pf hl
          obtain ⟨z', hfitz⟩ := hfit
          have hfitz₀ : FitsAt sem σ' gf' z' := hfitz
          exact ⟨acc, (_, σ'.putOut t x pf, q'),
            EMove.mk (part := E.part) hFf hmE hmv₁ ⟨z', (proof_fitsAt_out_iff ht' hpf hgf').2 hfitz₀⟩ hd,
            fun h => h, FrRel.out ht' hpf hgf'⟩
        | @give _ q' _ _ _ x₁ _ p₁ pf₁ o₁ hmE hpf₁ =>
          have hmv₀ : Move sem σ gf (.cont t x₁ p₁ o₁) σ' (E.part q') := hmv
          obtain ⟨ho, rfl, ⟨r', hr, hj⟩, rfl⟩ := hmv₀.proof_cont_inv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ho))
          obtain rfl := join_func hpf hpf₁
          obtain ⟨fr, hfr, hj'⟩ := join_assoc hgf hj
          obtain ⟨y, hy, hyr⟩ := join_assoc' hfr hr
          obtain rfl := join_func hpf (join_comm hy)
          have hfit₀ : Fits sem ((σ.dropOut t).dropTok t) (E.part q') := hfit
          have hyr' : Join pf ((σ.putOut t x pf).tokPart t) fr := hyr
          refine ⟨acc, (_, ((σ.putOut t x pf).dropOut t).dropTok t, q'),
            EMove.mk (part := E.part) hFf hmE
              (Move.cont (FMap.val_insert_self _ _ _) hyr' hj')
              (by rw [Cfg.proof_dropOut_putOut_self]; exact hfit₀) hd,
            fun h => h, ?_⟩
          rw [Cfg.proof_dropOut_putOut_self]
          exact FrRel.done
    | done =>
      cases hmove with
      | @mk _ _ σ' _ q'' B N l z hF hm hmv hfit hd =>
        rename_i D σ q
        have hm' : FrMove sem E t f (q, none) B N l acc q'' := hm
        cases hm' with
        | free hmE =>
          exact ⟨acc, _, EMove.mk (part := E.part) hF hmE hmv hfit hd, fun h => h, FrRel.done⟩
  bot := fun _ _ hR hb => hR.proof_atBot_iff.2 hb

theorem FrRel.proof_one {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRet M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) :
    FrRel M sem E t f (D, Cfg.one T t c pf o, q) (D, Cfg.one T t c p o, (q, some gf)) := by
  rw [← Cfg.proof_one_setThr T t c p pf o]
  exact FrRel.thr (FMap.val_single_self _ _) hpf hgf hs

theorem proof_frame_reach {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRet M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u') :
    ∃ v', (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v' ∧
      FrRel M sem E t f u' v' :=
  proof_frame_sim.reach (FrRel.proof_one hs hpf hgf) h

theorem proof_unframe_reach {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRet M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v') :
    ∃ u', (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u' ∧ FrRel M sem E t f u' v' :=
  proof_unframe_sim.reach (R := fun v u => FrRel M sem E t f u v) (FrRel.proof_one hs hpf hgf) h

end Sims

theorem SafeRet.proof_frame {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : SafeRet M sem D c p) (hpf : Join p f pf) : SafeRet M sem D c pf :=
  (Machine.SafeD.frame h hpf).conseq (fun _ _ _ => trivial) (fun _ _ ⟨_, _, hp⟩ => hp.elim)

theorem Le.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : Le M sem D c c' p) (hpf : Join p f pf) : Le M sem D c c' pf := by
  refine ⟨SafeRet.proof_frame h.safe hpf, SafeRet.proof_frame h.safe' hpf, ?_⟩
  have hW' := part_W1 (Fml := Fml) hW
  -- the start, for an environment and a table
  have start : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), Start E D₁ T t pf o q → Fits sem (Cfg.one T t c pf o) (E.part q) →
      ∃ gf, Join (E.part q) f gf ∧ Start (E.framed sem t f) D₁ T t p o (q, some gf) ∧
        Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf)) := by
    intro E _ D₁ q t T o hK ⟨z, hF⟩
    obtain ⟨gf, hgf⟩ := hF.proof_join_of_thr (FMap.val_single_self _ _) hpf
    have hp : supp p ⊆ D₁ := fun a ha => hK.part (by
      rw [hW' _ _ _ hpf]
      exact Finset.mem_union_left _ ha)
    have hf : supp f ⊆ D₁ := fun a ha => hK.part (by
      rw [hW' _ _ _ hpf]
      exact Finset.mem_union_right _ ha)
    have hgf' : supp gf ⊆ D₁ := by
      rw [hW' _ _ _ hgf]
      exact Finset.union_subset (hK.env.supp_part (Finset.Subset.refl _) hK.state) hf
    refine ⟨gf, hgf, ⟨hK.env.proof_framed hW hsem hK.id hf, hK.id, hK.tbl, hp, hK.tok,
      supports_pair hK.state fun π hπ => congrArg some (supports_iff_supp.2 hgf' π hπ)⟩, z, ?_⟩
    rw [← Cfg.proof_one_setThr T t c p pf o] at hF
    exact (proof_fitsAt_thr_iff (FMap.val_single_self _ _) hpf hgf).1 hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ D₁ q t T o hD hK hSp hF σ' q' ⟨hemp, D', hr⟩
    obtain ⟨gf, hgf, hK', hF'⟩ := start E D₁ q t T o hK hF
    obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := proof_frame_reach (SafeRet.mono h.safe hD) hpf hgf hr
    have hemp₁ : σ₁.pool.dom = ∅ := by
      cases hR₁ with
      | thr ht _ _ _ =>
        exact absurd (show _ ∈ (FMap.insert _ _ _).dom from Finset.mem_insert_self _ _)
          (by rw [show (FMap.insert _ _ _).dom = (∅ : Finset 𝔸) from hemp]; simp)
      | out _ _ _ => exact hemp
      | done => exact hemp
    obtain ⟨D₂, hr₂⟩ := (h.shows.ends (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' σ₁ q₁
      ⟨hemp₁, D₁', hr₁⟩).2
    obtain ⟨u₂, hr₃, hR₂⟩ := proof_unframe_reach (SafeRet.mono h.safe' hD) hpf hgf hr₂
    refine ⟨hemp, ?_⟩
    cases hR₁ with
    | thr ht _ _ _ =>
      exact absurd (FMap.mem_dom_of_eq_some ht) (by rw [hemp₁]; simp)
    | out ht₁ hpf₁ _ =>
      cases hR₂ with
      | thr ht _ _ _ => exact absurd (FMap.mem_dom_of_eq_some ht) (by rw [hemp₁]; simp)
      | out ht₂ hpf₂ _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₂))
        obtain rfl := join_func hpf₁ hpf₂
        exact ⟨_, hr₃⟩
    | done =>
      cases hR₂ with
      | done => exact ⟨_, hr₃⟩
  · intro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr⟩
    obtain ⟨gf, hgf, hK', hF'⟩ := start E D₁ q t T o hK hF
    obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := proof_frame_reach (SafeRet.mono h.safe hD) hpf hgf hr
    obtain ⟨D₂, σ₂, hr₂⟩ := h.shows.covers (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' q₁
      ⟨D₁', σ₁, hr₁⟩
    obtain ⟨⟨D₃, σ₃, q₃⟩, hr₃, hR₂⟩ := proof_unframe_reach (SafeRet.mono h.safe' hD) hpf hgf hr₂
    have e₁ : q₁.1 = q' := by cases hR₁ <;> rfl
    have e₂ : q₁.1 = q₃ := by cases hR₂ <;> rfl
    exact ⟨D₃, σ₃, by rw [← e₁, e₂]; exact hr₃⟩
  · intro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr, hdiv⟩
    obtain ⟨gf, hgf, hK', hF'⟩ := start E D₁ q t T o hK hF
    obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := proof_frame_reach (SafeRet.mono h.safe hD) hpf hgf hr
    obtain ⟨D₂, σ₂, hr₂, hdiv₂⟩ := h.shows.divAt (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp
      hF' q₁ ⟨D₁', σ₁, hr₁, proof_frame_sim.div hR₁ hdiv⟩
    obtain ⟨⟨D₃, σ₃, q₃⟩, hr₃, hR₂⟩ := proof_unframe_reach (SafeRet.mono h.safe' hD) hpf hgf hr₂
    have e₁ : q₁.1 = q' := by cases hR₁ <;> rfl
    have e₂ : q₁.1 = q₃ := by cases hR₂ <;> rfl
    have hdiv₃ := (proof_unframe_sim (M := M)).div (R := fun v u => FrRel M sem E t f u v) hR₂ hdiv₂
    exact ⟨D₃, σ₃, by rw [← e₁, e₂]; exact hr₃, by rw [← e₁, e₂]; exact hdiv₃⟩
  · intro E _ D₁ q t T o hD hK hSp hF hinf
    obtain ⟨gf, hgf, hK', hF'⟩ := start E D₁ q t T o hK hF
    have hinf₁ := proof_frame_sim.inf (FrRel.proof_one (T := T) (SafeRet.mono h.safe hD) hpf hgf) hinf
    have hinf₂ := h.shows.infs (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' hinf₁
    exact (proof_unframe_sim (M := M)).inf (R := fun v u => FrRel M sem E t f u v)
      (FrRel.proof_one (T := T) (SafeRet.mono h.safe' hD) hpf hgf) hinf₂

end Pool

end SSA
