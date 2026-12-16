module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSafe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section Cells

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

theorem proof_cell_flip_part {ℓ : 𝔸} {c cz : LCell Fml} {e z : Part 𝔸 W Fml}
    (hj : Join e (cell W ℓ c) z) (hz : z.2.2.1.val ℓ = some cz) (hs : c.held = cz.held) (b : Bool) :
    Join e (cell W ℓ (c.setHeld b)) (z.1, z.2.1, z.2.2.1.insert ℓ (cz.setHeld b), z.2.2.2) := by
  obtain ⟨h1, h2, h3, h5⟩ := hj
  refine ⟨h1, h2, fun x => ?_, h5⟩
  by_cases hx : x = ℓ
  · subst hx
    have h4 := h3 x
    rw [show (cell W x c).2.2.1.val x = some c from FMap.val_single_self x _, hz] at h4
    rw [show (cell W x (c.setHeld b)).2.2.1.val x = some (c.setHeld b) from FMap.val_single_self x _,
      FMap.val_insert_self]
    cases hex : e.2.2.1.val x with
    | none =>
      rw [hex] at h4
      obtain rfl : cz = c := Option.some.inj h4
      exact rfl
    | some c₀ =>
      rw [hex] at h4
      obtain ⟨k1, k2, k3, k4, k5⟩ := OJoin.some_iff.1 h4
      have hc₀ : c₀.held = false := by
        cases h : c₀.held
        · rfl
        · cases hc : c.held
          · rw [← hs, hc, h] at k5
            exact absurd k5 (by decide)
          · exact (k4 ⟨h, hc⟩).elim
      refine OJoin.some_iff.2 ⟨k1, k2, k3, fun h => ?_, ?_⟩
      · rw [hc₀] at h
        exact Bool.false_ne_true h.1
      · rw [hc₀, Bool.false_or]
        rfl
  · have h4 := h3 x
    rw [show (cell W ℓ c).2.2.1.val x = none from FMap.val_single_of_ne hx _] at h4
    rw [show (cell W ℓ (c.setHeld b)).2.2.1.val x = none from FMap.val_single_of_ne hx _,
      FMap.val_insert_of_ne _ hx]
    exact h4

theorem proof_cell_sub_fml {ℓ : 𝔸} {c cz : LCell Fml} {z : Part 𝔸 W Fml} (h : Sub (cell W ℓ c) z)
    (hz : z.2.2.1.val ℓ = some cz) : cz.fml = c.fml ∧ (c.held = true → cz.held = true) := by
  obtain ⟨cz', e, hc⟩ := cell_sub h
  obtain rfl : cz = cz' := Option.some.inj (hz.symm.trans e)
  rcases hc with rfl | ⟨c₀, h1, h2, -, -, h5⟩
  · exact ⟨rfl, id⟩
  · refine ⟨h2.trans h1, fun hh => ?_⟩
    rw [h5, hh, Bool.or_true]

theorem proof_cell_plain_of_set {ℓ : 𝔸} {c cz : LCell Fml} {e z z₁ : Part 𝔸 W Fml}
    (hj : Join e (cell W ℓ c) z) (hj₁ : Join e (cell W ℓ (c.setHeld true)) z₁)
    (hz : z.2.2.1.val ℓ = some cz) (hc : c.held = false) : cz.held = false := by
  have h4 := hj.2.2.1 ℓ
  have h5 := hj₁.2.2.1 ℓ
  rw [show (cell W ℓ c).2.2.1.val ℓ = some c from FMap.val_single_self ℓ _, hz] at h4
  rw [show (cell W ℓ (c.setHeld true)).2.2.1.val ℓ = some (c.setHeld true) from
    FMap.val_single_self ℓ _] at h5
  cases hex : e.2.2.1.val ℓ with
  | none =>
    rw [hex] at h4
    obtain rfl : cz = c := Option.some.inj h4
    exact hc
  | some c₀ =>
    rw [hex] at h4 h5
    obtain ⟨-, -, -, -, k5⟩ := OJoin.some_iff.1 h4
    obtain ⟨c', ⟨-, -, -, k4, -⟩, -⟩ := OJoin.some_some_iff.1 h5
    have hc₀ : c₀.held = false := by
      cases h : c₀.held
      · rfl
      · exact (k4 ⟨h, rfl⟩).elim
    rw [k5, hc₀, hc]
    rfl

end Cells

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

namespace TAct

variable {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}

theorem proof_fork_inv {a : 𝔸} {Q : Fml} (h : TAct sem T p (.fork a Q) T' p') :
    T.th.val a = none ∧ Join p (hdl W a Q) p' ∧ T' = T.thIns a (Q, .running) := by
  cases h
  exact ⟨by assumption, by assumption, rfl⟩

theorem proof_join_inv {a : 𝔸} {pq : Part 𝔸 W Fml} (h : TAct sem T p (.join a pq) T' p') :
    ∃ (Q : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (hdl W a Q) p ∧
      T.th.val a = some (Q, .stopped pq) ∧ Join p₀ pq p' ∧ T' = T.thDel a := by
  cases h
  exact ⟨_, _, by assumption, by assumption, by assumption, rfl⟩

theorem proof_detach_inv {a : 𝔸} (h : TAct sem T p (.detach a) T' p') :
    ∃ (Q : Fml) (e : ThrE (Part 𝔸 W Fml)), Join p' (hdl W a Q) p ∧ (∀ pq ∈ sem Q, pq = emp) ∧
      T.th.val a = some (Q, e) ∧ e.part = emp ∧ T' = T.thDel a := by
  cases h
  exact ⟨_, _, by assumption, by assumption, by assumption, by assumption, rfl⟩

theorem proof_newlock_inv {ℓ : 𝔸} {R : Fml} {pR : Part 𝔸 W Fml}
    (h : TAct sem T p (.newlock ℓ R pR) T' p') :
    ∃ p₀ : Part 𝔸 W Fml, Precise sem R ∧ T.lk.val ℓ = none ∧ pR ∈ sem R ∧ Join pR p₀ p ∧
      Join p₀ (cell W ℓ (LCell.full false R)) p' ∧ T' = T.lkIns ℓ (R, .free pR) := by
  cases h
  exact ⟨_, by assumption, by assumption, by assumption, by assumption, by assumption, rfl⟩

theorem proof_acquire_inv {ℓ : 𝔸} {r : Part 𝔸 W Fml} (h : TAct sem T p (.acquire ℓ r) T' p') :
    ∃ (cl : LCell Fml) (p₀ p₁ : Part 𝔸 W Fml), cl.held = false ∧ Join p₀ (cell W ℓ cl) p ∧
      T.lk.val ℓ = some (cl.fml, .free r) ∧ Join p₀ (cell W ℓ (cl.setHeld true)) p₁ ∧
      Join p₁ r p' ∧ T' = T.lkIns ℓ (cl.fml, .held) := by
  cases h
  exact ⟨_, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, rfl⟩

theorem proof_release_inv {ℓ : 𝔸} {pR : Part 𝔸 W Fml} (h : TAct sem T p (.release ℓ pR) T' p') :
    ∃ (cl : LCell Fml) (p₀ p₁ : Part 𝔸 W Fml), cl.held = true ∧ Join p₀ (cell W ℓ cl) p ∧
      T.lk.val ℓ = some (cl.fml, .held) ∧ pR ∈ sem cl.fml ∧ Join pR p₁ p₀ ∧
      Join p₁ (cell W ℓ (cl.setHeld false)) p' ∧ T' = T.lkIns ℓ (cl.fml, .free pR) := by
  cases h
  exact ⟨_, _, _, by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, rfl⟩

theorem proof_destroy_inv {ℓ : 𝔸} {r : Part 𝔸 W Fml} (h : TAct sem T p (.destroy ℓ r) T' p') :
    ∃ (R : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (cell W ℓ (LCell.full false R)) p ∧
      T.lk.val ℓ = some (R, .free r) ∧ Join p₀ r p' ∧ T' = T.lkDel ℓ := by
  cases h
  exact ⟨_, _, by assumption, by assumption, by assumption, rfl⟩

theorem proof_running_of {l : Lbl 𝔸 W Fml} (h : TAct sem T p l T' p') {t : 𝔸} {Q : Fml}
    (hne : ∀ a Q', l = .fork a Q' → a ≠ t) (hr : T'.th.val t = some (Q, .running)) :
    T.th.val t = some (Q, .running) := by
  cases h with
  | fork a Q' ha hj =>
    have hta : t ≠ a := (hne a Q' rfl).symm
    rwa [show (T.thIns a (Q', .running)).th.val t = T.th.val t from
      FMap.val_insert_of_ne _ hta _] at hr
  | stop a Q' pq ha hpq hj =>
    by_cases hta : t = a
    · subst hta
      rw [show (T.thIns t (Q', .stopped pq)).th.val t = some (Q', .stopped pq) from
        FMap.val_insert_self _ _ _] at hr
      simp at hr
    · rwa [show (T.thIns a (Q', .stopped pq)).th.val t = T.th.val t from
        FMap.val_insert_of_ne _ hta _] at hr
  | join a Q' pq hj ha hj' =>
    by_cases hta : t = a
    · subst hta
      rw [show (T.thDel t).th.val t = none from FMap.val_erase_self _ _] at hr
      cases hr
    · rwa [show (T.thDel a).th.val t = T.th.val t from FMap.val_erase_of_ne _ hta] at hr
  | detach a Q' e hj hQ ha he =>
    by_cases hta : t = a
    · subst hta
      rw [show (T.thDel t).th.val t = none from FMap.val_erase_self _ _] at hr
      cases hr
    · rwa [show (T.thDel a).th.val t = T.th.val t from FMap.val_erase_of_ne _ hta] at hr
  | newlock ℓ R pR hP hl hpR hj hj' => exact hr
  | acquire ℓ cl r hh hj hl hj₁ hj' => exact hr
  | release ℓ cl pR hh hj hl hpR hj₀ hj' => exact hr
  | destroy ℓ R r hj hl hj' => exact hr

end TAct

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
  {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

namespace GoodQ

theorem proof_safe_other (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodQ M sem Qr D σ g) {τ : Cfg 𝔸 S W Fml X} (hD : D ⊆ D') {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p))
    (htok : ∀ Q, σ.tok.val t = some Q → τ.tok.val t = some Q) :
    M.SafeD sem (Qr t) (τ.stopPost sem t) D' c p :=
  (hG.safe t c p ht).weaken hD (hmono _)
    (fun _ _ _ _ ⟨Q, hQ, hq⟩ => ⟨Q, htok Q hQ, hq⟩)

theorem proof_of_setThr (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodQ M sem Qr D σ g) {τ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml} {D₁ : Finset 𝔸}
    (hpool : τ.pool = σ.pool) (hD : D ⊆ D') (hD₁ : D₁ ⊆ D') (hfit : Fits sem (τ.setThr t c' p') g)
    (htok : ∀ s Q, σ.tok.val s = some Q → τ.tok.val s = some Q)
    (hs : M.SafeD sem (Qr t) (σ.stopPost sem t) D₁ c' p') :
    GoodQ M sem Qr D' (τ.setThr t c' p') g := by
  refine ⟨hfit, fun s c p hsp => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show (τ.setThr s c' p').pool.val s = some (c', p') from FMap.val_insert_self _ _ _] at hsp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
    exact hs.weaken hD₁ (hmono _)
      (fun _ _ _ _ ⟨Q, hQ, hq⟩ => ⟨Q, htok s Q hQ, hq⟩)
  · rw [show (τ.setThr t c' p').pool.val s = τ.pool.val s from FMap.val_insert_of_ne _ hst _,
      hpool] at hsp
    exact hG.proof_safe_other hmono hD hsp (htok s)

theorem proof_of_dropThr (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodQ M sem Qr D σ g) {τ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    (hpool : τ.pool = σ.pool.erase t) (hD : D ⊆ D') (hfit : Fits sem τ g)
    (htok : ∀ s Q, s ≠ t → σ.tok.val s = some Q → τ.tok.val s = some Q) :
    GoodQ M sem Qr D' τ g := by
  refine ⟨hfit, fun s c p hsp => ?_⟩
  rw [hpool] at hsp
  by_cases hst : s = t
  · subst hst
    rw [FMap.val_erase_self] at hsp
    cases hsp
  · rw [FMap.val_erase_of_ne _ hst] at hsp
    exact hG.proof_safe_other hmono hD hsp (fun Q => htok s Q hst)

theorem proof_not_fault (hG : GoodQ M sem Qr D σ g) : ¬ Fault M sem σ g := by
  intro hf
  cases hf with
  | base ht hz hnone =>
    obtain ⟨E, -, hpE⟩ := hz.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
    rw [Cfg.part_thr_of ht] at hpE
    exact ((hG.safe _ _ _ ht).unfold.base _ _ _ rfl E.1 _ hpE.1).1 hnone
  | fork ht hn =>
    obtain ⟨hP, pc, pp, hpc, hj, -⟩ := (hG.safe _ _ _ ht).unfold.fork _ _ _ rfl
    exact hn ⟨hP, pc, pp, hpc, hj⟩
  | stop ht hn =>
    obtain ⟨Q, hQ, hp⟩ := (hG.safe _ _ _ ht).unfold.stop _ rfl
    exact hn Q hQ hp
  | join ht hn =>
    obtain ⟨Qf, p₀, hj, -⟩ := (hG.safe _ _ _ ht).unfold.join _ _ rfl
    exact hn ⟨Qf, p₀, hj⟩
  | detach ht hn =>
    obtain ⟨Qf, p₀, hj, he, -⟩ := (hG.safe _ _ _ ht).unfold.detach _ _ rfl
    exact hn ⟨Qf, p₀, hj, he⟩
  | newlock ht hn =>
    obtain ⟨hP, pR, p₀, hm, hj, -⟩ := (hG.safe _ _ _ ht).unfold.newlock _ _ rfl
    exact hn ⟨hP, pR, p₀, hm, hj⟩
  | acquire ht hn =>
    obtain ⟨cl, p₀, hh, hj, -⟩ := (hG.safe _ _ _ ht).unfold.acquire _ _ rfl
    exact hn ⟨cl, p₀, hh, hj⟩
  | release ht hn =>
    obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', -⟩ := (hG.safe _ _ _ ht).unfold.release _ _ rfl
    exact hn ⟨cl, p₀, pR, p₁, hh, hj, hm, hj'⟩
  | destroy ht hn =>
    obtain ⟨Rf, p₀, hj, -⟩ := (hG.safe _ _ _ ht).unfold.destroy _ _ rfl
    exact hn ⟨Rf, p₀, hj⟩

theorem proof_step {t : 𝔸} {B N : Finset 𝔸} (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂)
    (hG : GoodQ M sem Qr D σ g) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) : GoodQ M sem Qr (D ∪ N) σ' g := by
  have hfit := h.fits hG.fits
  obtain ⟨z, hFz⟩ := hG.fits
  cases h with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    obtain ⟨-, hst⟩ := (hG.safe _ _ _ ht).unfold.base k v κ rfl e.1 z₀.1 hpe.1
    obtain ⟨h'', hj'', hs⟩ := hst B b w' hact hd
    obtain rfl : h' = h'' := join_cancel hj' hj''
    exact hG.proof_of_setThr hmono rfl Finset.subset_union_left
      (by rw [Finset.union_assoc]) hfit (fun _ _ h => h) hs
  | @fork P Q κ p pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨hth, hjh, rfl⟩ := hact.proof_fork_inv
    obtain ⟨-, pc', pp₀, hpc', hsplit', hall⟩ := (hG.safe _ _ _ ht).unfold.fork P Q κ rfl
    obtain rfl : pc = pc' :=
      hP _ _ _ hpc hpc' (Sub.of_join_left hsplit) (Sub.of_join_left hsplit')
    obtain rfl : pp = pp₀ := join_cancel (join_comm hsplit) (join_comm hsplit')
    have haD : a ∉ D := Finset.disjoint_singleton_left.1 hd
    have hDa : insert a D ⊆ D ∪ {a} := by
      rw [Finset.union_comm, ← Finset.insert_eq]
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hta : t ≠ a := fun e => hap (e ▸ htm)
    refine ⟨hfit, fun s c q hsq => ?_⟩
    by_cases hst : s = t
    · subst hst
      rw [show ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Q, .running))).setThr s (κ (Sum.inl a)) pp').setTok a Q).pool.val s =
          some (κ (Sum.inl a), pp') from FMap.val_insert_self _ _ _] at hsq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsq)
      refine ((hall a haD).2 pp' hjh).weaken hDa (hmono _)
        (fun _ _ _ _ ⟨Q', hQ', hq⟩ => ⟨Q', ?_, hq⟩)
      exact (FMap.val_insert_of_ne σ.tok hta Q).trans hQ'
    · rw [show ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Q, .running))).setThr t (κ (Sum.inl a)) pp').setTok a Q).pool.val s =
          (σ.pool.insert a (κ (Sum.inr PUnit.unit), pc)).val s from
          FMap.val_insert_of_ne _ hst _] at hsq
      by_cases hsa : s = a
      · subst hsa
        rw [FMap.val_insert_self] at hsq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsq)
        exact ((hall s haD).1).weaken hDa (fun _ _ _ => Set.empty_subset _)
          (fun _ _ _ _ hq => ⟨Q, FMap.val_insert_self σ.tok s Q, hq⟩)
      · rw [FMap.val_insert_of_ne _ hsa] at hsq
        exact hG.proof_safe_other hmono Finset.subset_union_left hsq (fun Q' hQ' =>
          (FMap.val_insert_of_ne σ.tok hsa Q).trans hQ')
  | @stop κ p Q ht htok hth hpQ =>
    exact hG.proof_of_dropThr hmono rfl Finset.subset_union_left hfit
      (fun s Q' hs h => (FMap.val_erase_of_ne σ.tok hs).trans h)
  | @stopRest κ p r' Q ht htok hpQ hth hr =>
    exact hG.proof_of_dropThr hmono rfl Finset.subset_union_left hfit
      (fun s Q' hs h => (FMap.val_erase_of_ne σ.tok hs).trans h)
  | @ret x p ht =>
    exact hG.proof_of_dropThr hmono rfl Finset.subset_union_left hfit (fun _ _ _ h => h)
  | @join a κ p pq p' T' ht hact =>
    obtain ⟨Q, p₀, hj, ha, hj', rfl⟩ := hact.proof_join_inv
    obtain ⟨Qf, p₀', hj₀, hall⟩ := (hG.safe _ _ _ ht).unfold.join a κ rfl
    obtain rfl : Q = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₀ = p₀' := join_cancel hj hj₀
    exact hG.proof_of_setThr hmono rfl Finset.subset_union_left (Finset.Subset.refl _) hfit (fun _ _ h => h)
      (hall pq (hFz.good.stopped a Q pq ha) p' hj')
  | @detach a κ p p' T' ht hact =>
    obtain ⟨Q, e, hj, hQ, ha, he, rfl⟩ := hact.proof_detach_inv
    obtain ⟨Qf, p₀', hj₀, -, hs⟩ := (hG.safe _ _ _ ht).unfold.detach a κ rfl
    obtain rfl : Q = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p' = p₀' := join_cancel hj hj₀
    exact hG.proof_of_setThr hmono rfl Finset.subset_union_left Finset.subset_union_left hfit (fun _ _ h => h) hs
  | @newlock R κ p r p' ℓ T' ht hact =>
    obtain ⟨p₀, hP, hl, hr, hj, hj', rfl⟩ := hact.proof_newlock_inv
    obtain ⟨-, pR', p₀', hr', hj₀, hall⟩ := (hG.safe _ _ _ ht).unfold.newlock R κ rfl
    obtain rfl : r = pR' := hP _ _ _ hr hr' (Sub.of_join_left hj) (Sub.of_join_left hj₀)
    obtain rfl : p₀ = p₀' := join_cancel (join_comm hj) (join_comm hj₀)
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    exact hG.proof_of_setThr hmono rfl Finset.subset_union_left
      (by rw [Finset.union_comm, ← Finset.insert_eq]) hfit (fun _ _ h => h) (hall ℓ hlD p' hj')
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨cl, p₀, p₁, hh, hj, hl, hj₁, hj', rfl⟩ := hact.proof_acquire_inv
    obtain ⟨cl', p₀', hh', hj₀, hall⟩ := (hG.safe _ _ _ ht).unfold.acquire ℓ κ rfl
    obtain ⟨c, hc, -⟩ := cell_sub (Sub.of_join_right hj)
    have hch : c.held = false := proof_cell_plain_of_set hj hj₁ hc hh
    obtain rfl := join_func hj₁ (proof_cell_flip_part hj hc (hh.trans hch.symm) true)
    have hfml : cl.fml = cl'.fml :=
      (proof_cell_sub_fml (Sub.of_join_right hj) hc).1.symm.trans
        (proof_cell_sub_fml (Sub.of_join_right hj₀) hc).1
    have hr : r ∈ sem cl'.fml := hfml ▸ hFz.good.free ℓ cl.fml r hl
    exact hG.proof_of_setThr hmono rfl Finset.subset_union_left (Finset.Subset.refl _) hfit (fun _ _ h => h)
      (hall r hr _ p' (proof_cell_flip_part hj₀ hc (hh'.trans hch.symm) true) hj')
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨cl, p₀, p₁, hh, hj, hl, hr, hj₀, hj', rfl⟩ := hact.proof_release_inv
    obtain ⟨cl', q₀, pR', q₁, hh', hjq, hr', hjq₀, hall⟩ :=
      (hG.safe _ _ _ ht).unfold.release ℓ κ rfl
    obtain ⟨c, hc, -⟩ := cell_sub (Sub.of_join_right hj)
    have hfml : cl.fml = cl'.fml :=
      (proof_cell_sub_fml (Sub.of_join_right hj) hc).1.symm.trans
        (proof_cell_sub_fml (Sub.of_join_right hjq) hc).1
    have hP : Precise sem cl.fml := hFz.good.precise ℓ _ hl
    obtain rfl : r = pR' := hP _ _ _ hr (hfml ▸ hr')
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hj))
      (Sub.trans (Sub.of_join_left hjq₀) (Sub.of_join_left hjq))
    obtain ⟨x, hx, hrx⟩ := join_assoc hj₀ hj
    obtain ⟨y, hy, hry⟩ := join_assoc hjq₀ hjq
    obtain rfl : x = y := join_cancel (join_comm hrx) (join_comm hry)
    obtain ⟨cx, hcx, -⟩ := cell_sub (Sub.of_join_right hx)
    have hcxh : cx.held = true := (proof_cell_sub_fml (Sub.of_join_right hx) hcx).2 hh
    obtain rfl := join_func hj' (proof_cell_flip_part hx hcx (hh.trans hcxh.symm) false)
    exact hG.proof_of_setThr hmono rfl Finset.subset_union_left Finset.subset_union_left hfit (fun _ _ h => h)
      (hall _ (proof_cell_flip_part hy hcx (hh'.trans hcxh.symm) false))
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨R, p₀, hj, hl, hj', rfl⟩ := hact.proof_destroy_inv
    obtain ⟨Rf, p₀', hj₀, hall⟩ := (hG.safe _ _ _ ht).unfold.destroy ℓ κ rfl
    obtain rfl : R = Rf := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right hj)).symm.trans (cell_full_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₀ = p₀' := join_cancel hj hj₀
    exact hG.proof_of_setThr hmono rfl Finset.subset_union_left (Finset.Subset.refl _) hfit (fun _ _ h => h)
      (hall r (hFz.good.free ℓ R r hl) p' hj')

theorem proof_move {l : MvLbl 𝔸 W Fml X} (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂)
    (hG : GoodQ M sem Qr D σ g) (h : Move sem σ g l σ' g')
    (hfit : Fits sem σ' g') : GoodQ M sem Qr D σ' g' := by
  cases h with
  | quiet _ => exact ⟨hfit, hG.safe⟩
  | node hact hnew => exact ⟨hfit, fun s c p hsp => hG.safe s c p hsp⟩
  | @cont _ t x p p' ho _ _ =>
    obtain ⟨z, hF⟩ := hG.fits
    refine ⟨hfit, fun s c p₁ hsp =>
      (hG.safe s c p₁ hsp).weaken (Finset.Subset.refl _) (hmono _) ?_⟩
    rintro D₁ _ _ q ⟨Q, hQ, hq⟩
    have hst : s ≠ t := fun e => Finset.disjoint_left.1 hF.out
      (FMap.mem_dom_of_eq_some hsp) (e ▸ FMap.mem_dom_of_eq_some ho)
    exact ⟨Q, (FMap.val_erase_of_ne σ.tok hst).trans hQ, hq⟩

theorem proof_run {e : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)}
    (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂)
    (hr : Run M sem D σ g e D' σ' g') : GoodQ M sem Qr D σ g → GoodQ M sem Qr D' σ' g' := by
  induction hr with
  | nil => exact id
  | step hs hd _ ih => exact fun hG => ih (hG.proof_step hmono hs hd)
  | move hm hf _ ih => exact fun hG => ih (hG.proof_move hmono hm hf)

end GoodQ

end Pool

end SSA
