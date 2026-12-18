module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrDesA.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrDesA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (LibSt markHeld stripTok)
open _root_.SSA.V15c66f83.SC.Pool (lkDel_smul_self)
open _root_.SSA.V96c4f21a.SC.Pool (ftf_fwdAt_own fwd_priv_apart fwd_priv_fixed)
open _root_.SSA.Vf0941925.SC.Pool (ftf_backTbl_update_at)

theorem proof_fty_destroy_prod {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p₀ p' r : Part 𝔸 W Fml}
    {t ℓ : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} (c' : Tree (thrSigF 𝔸 Fml S).R X) {R : Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hl : σ.lk.val ℓ = some (R, .free r)) (hj : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hj' : Join p₀ r p') :
    BigJoin (((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t c' p').part g)
      ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t c' p').slots
      ((z.1, z.2.1, z.2.2.1.erase ℓ, z.2.2.2) : Part 𝔸 W Fml) ∧
    Join ((z.1, z.2.1, z.2.2.1.erase ℓ, z.2.2.2) : Part 𝔸 W Fml) (cell W ℓ (LCell.full false R))
      z := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hi : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  obtain ⟨E, hE, hpE⟩ := hz.take hi
  rw [Cfg.part_thr_of ht] at hpE
  have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
  obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(by simp), hjs⟩)
  rw [Cfg.part_lock_of hl] at hje
  have hz' : z.2.2.1.val ℓ = some (LCell.full false R) :=
    cell_full_sub ((Sub.of_join_right hj).trans ⟨E, join_comm hpE⟩)
  refine ⟨?_, join_cell_erase hz'⟩
  obtain ⟨y, hy, hyc⟩ := join_xchg hj hpE
  obtain rfl : y = _ := join_cancel hyc (join_cell_erase hz')
  obtain ⟨x, hx, hxe⟩ := join_assoc' hy hje
  obtain rfl := join_func hj' hx
  have hi' : Slot.thr t ∈ (σ.withTbl (σ.toTbl.lkDel ℓ)).slots := by
    rw [Cfg.slots_lkDel]; exact Finset.mem_erase.2 ⟨by simp, hi⟩
  rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hi', Cfg.part_lkDel,
    Cfg.slots_lkDel]
  exact BigJoin.del2 emp hi (by simp) he hxe

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fty_priv (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtyCaseOk M sem E fz own G Rs F τz d Jr (fun θ _ x ℓ _ => θ ℓ ∈ x.priv) := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC hat hfit hl hb hacc hMv hF hB htk hJ ho
    hkp ho'
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hT₀ =>
  cases hn
  cases hT₀ with
  | destroy _ R _ hjp hT₀l hjp' =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hplain hT =>
  cases hT with
  | destroy _ R' _ hjg hσl hjg' =>
  rename_i s p p' T₀ κ p₀ g₀
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hxs : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  -- the real thread is in the rest: the phase is after the result of the round is taken
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  -- the two formulas of the lock are the same
  have hRR : R' = R := by
    have h1 : Sub p ga := by
      have := sub_of_slot hat.prodR (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
      rwa [Cfg.part_thr_of hs] at this
    have h2 := cell_full_sub ((Sub.of_join_right hjp).trans h1)
    have h3 := cell_full_sub (Sub.of_join_right hjg)
    rw [h2] at h3
    exact (congrArg LCell.fml (Option.some.inj h3)).symm
  subst hRR
  set π : FinPerm 𝔸 := bdPerm pre with hπ
  have hfix : π (θ ℓ) = θ ℓ := fwd_priv_fixed hat _ hC
  set μ : FinPerm 𝔸 := π⁻¹ * θ with hμ
  have hπμ : π * μ = θ := by rw [hμ, mul_inv_cancel_left]
  have hμℓ : μ ℓ = θ ℓ := by
    rw [hμ, FinPerm.mul_apply, FinPerm.inv_apply_of_fixes hfix]
  -- the lazy rest is the real rest renamed by `μ`
  have hpl : π • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by
    rw [hμ, mul_smul, ← hpl, inv_smul_smul]
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨.inr .destroy, μ ℓ⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ hs
  -- the own table has the lock, with the entry of the real table renamed
  have hlkR : ((θ • ρ).withTbl (θ • σr).toTbl).lk.val (θ ℓ) = some (θ • (R', LockE.free r)) :=
    FMap.smul_val_of_some θ hσl
  have hxl : x.pool.lk.val (θ ℓ) = some (μ • (R', LockE.free r)) := by
    have e := hat.tbl.lk (θ ℓ)
    rw [hlkR] at e
    have e2 : (π • x.pool).lk.val (θ ℓ) = (x.pool.lk.val (θ ℓ)).map (π • ·) := by
      show (π • x.pool.lk).val (θ ℓ) = _
      rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hfix]
    rw [e2] at e
    cases hx0 : x.pool.lk.val (θ ℓ) with
    | none =>
      rw [hx0] at e
      simp only [Option.map_none] at e
      by_cases hc : θ ℓ ∈ (∅ : Finset 𝔸) ∨ θ ℓ ∈ x.park.2.2.1.dom
      · rw [ite_eq_left hc] at e
        cases e
      · rw [ite_eq_right hc] at e
        exact absurd (FMap.mem_dom_of_eq_some e.symm)
          (fun h => Finset.disjoint_left.1 (fwd_priv_apart hat) hC (Finset.mem_union_left _ h))
    | some e0 =>
      rw [hx0] at e
      simp only [Option.map_some] at e
      rw [ite_eq_left (Or.inl hC)] at e
      have e3 := congrArg (fun v => π⁻¹ • v) (Option.some.inj e)
      simp only [inv_smul_smul] at e3
      rw [← e3, hμ, mul_smul]
  have hxl' : x.pool.toTbl.lk.val (μ ℓ) = some (μ • R', LockE.free (μ • r)) := by
    rw [hμℓ]; exact hxl
  -- the lazy step in the own table
  have hjl : Join (μ • p₀) (cell W (μ ℓ) (LCell.full false (μ • R'))) (μ • p) := by
    have := NomSepAlg.join_smul μ hjp
    rwa [smul_cell] at this
  have hjl' : Join (μ • p₀) (μ • r) (μ • p') := NomSepAlg.join_smul μ hjp'
  have hTl : TAct sem x.pool.toTbl (μ • p) (.destroy (μ ℓ) (μ • r))
      (x.pool.toTbl.lkDel (μ ℓ)) (μ • p') := TAct.destroy (μ ℓ) (μ • R') (μ • r) hjl hxl' hjl'
  have hstl : Step M sem (x.pool.withTbl x.pool.toTbl) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (μ s) ∅
      (supp (μ • r)) ((x.pool.withTbl (x.pool.toTbl.lkDel (μ ℓ))).setThr (μ s)
        ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • p')) :=
    Step.destroy htx hTl
  have hph := hat.phase
  rcases hph with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hpool
  obtain ⟨hprod, hjz⟩ := proof_fty_destroy_prod (σ := x.pool) (g := (SSA.SC.Pool.Env.liberal M sem E F).part x.env)
    ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) hI.prodOk htx hxl' hjl hjl'
  set σ₂' : Cfg 𝔸 S W Fml Y := (x.pool.withTbl (x.pool.toTbl.lkDel (μ ℓ))).setThr (μ s)
    ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • p') with hσ₂'
  set g₁' : Part 𝔸 W Fml := (x.prod.1, x.prod.2.1, x.prod.2.2.1.erase (μ ℓ), x.prod.2.2.2)
    with hg₁'
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅, x.park⟩ with hx'
  have hx'lk : x'.pool.lk = x.pool.lk.erase (μ ℓ) := rfl
  have hμℓP : μ ℓ ∈ x.priv := by rw [hμℓ]; exact hC
  -- the part shown does not change: the cell is at an entry that the rest made
  have hsh : (LzSt.shown x') = (LzSt.shown x) := by
    have hst : stripTok x'.priv x'.prod = stripTok x.priv x.prod := by
      show stripTok (x.priv ∪ ∅) g₁' = _
      rw [Finset.union_empty]
      refine stripTok_eq_of_join hjz rfl fun n hn => ?_
      simp [tkn, cell] at hn
      rw [hn]; exact hμℓP
    have hset : ((x'.pool.lk.dom \ x'.priv).filter fun ℓ =>
        (x'.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false) =
        ((x.pool.lk.dom \ x.priv).filter fun ℓ =>
        (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false) := by
      ext n
      have hp' : x'.priv = x.priv ∪ ∅ := rfl
      simp only [Finset.mem_filter, Finset.mem_sdiff, hx'lk, hp', Finset.union_empty]
      by_cases hn : n = μ ℓ
      · subst hn
        simp [hμℓP]
      · rw [FMap.val_erase_of_ne _ hn, FMap.dom_erase, Finset.mem_erase]
        simp [hn]
    simp only [LzSt.shown]
    rw [hst, hset]
  -- the real rest after
  have hπμs : π (μ s) = θ s := by rw [← FinPerm.mul_apply, hπμ]
  have he2 : π • (((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y),
      μ • p') = θ • (κ PUnit.unit, p') := by
    show (π • (μ • κ (μ⁻¹ • PUnit.unit)), π • (μ • p')) = (θ • κ PUnit.unit, θ • p')
    refine Prod.ext ?_ ?_
    · show π • μ • κ (μ⁻¹ • PUnit.unit) = θ • κ PUnit.unit
      rw [← mul_smul, hπμ]
    · show π • μ • p' = θ • p'
      rw [← mul_smul, hπμ]
  have hrest : BackPool π σl x' (θ • ρ.setThr s (κ PUnit.unit) p') := by
    refine ⟨?_, hat.rest.tok, hat.rest.out, ?_⟩
    · show θ • (ρ.pool.insert s (κ PUnit.unit, p')) =
        π • (x.pool.pool.insert (μ s) ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit, μ • p'))
      rw [FMap.smul_insert, FMap.smul_insert, hpl, hπμs, he2]
    · obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat.rest.rest
      refine ⟨r₀, ph, hr₀, ?_, hrr⟩
      show BigJoin _ (x.pool.th.dom.filter fun a => a ∉ x.priv ∪ ∅ ∧ a ∉ σl.th.dom) ph
      rw [Finset.union_empty]
      exact hph
  -- the real table after: the lock leaves the two tables
  have hσllk : σl.lk.val (θ ℓ) = none := FMap.val_eq_none fun h =>
    Finset.disjoint_left.1 (fwd_priv_apart hat) hC (Finset.mem_union_left _ h)
  have htbl : BackTbl π ∅ σl x'
      ((θ • ρ.setThr s (κ PUnit.unit) p').withTbl
        (θ • σr.withTbl (σr.toTbl.lkDel ℓ)).toTbl) := by
    refine ftf_backTbl_update_at hat.tbl hfix
      (fun n hn => by
        show (x.pool.lk.erase (μ ℓ)).val n = _
        rw [hμℓ]; exact FMap.val_erase_of_ne _ hn)
      (fun n _ => rfl)
      (fun n _ => by
        show n ∈ x.priv ∪ ∅ ↔ n ∈ x.priv
        rw [Finset.union_empty])
      (fun n _ => Iff.rfl) (fun n _ => Iff.rfl)
      (fun n hn => by
        show (θ • σr.toTbl.lkDel ℓ).lk.val n = (θ • σr.toTbl).lk.val n
        rw [Tbl.smul_lkDel]
        exact FMap.val_erase_of_ne _ hn)
      (fun n _ => rfl) ?_ ?_
    · have h1 : (π • x'.pool).lk.val (θ ℓ) = none := by
        show (π • (x.pool.lk.erase (μ ℓ))).val (θ ℓ) = none
        rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hfix, ← hμℓ, FMap.val_erase_self]
        rfl
      show (θ • σr.toTbl.lkDel ℓ).lk.val (θ ℓ) = _
      rw [lkDel_smul_self, h1]
      dsimp only
      rw [hσllk]
      exact (ite_self _).symm
    · refine (hat.tbl.th (θ ℓ)).trans ?_
      show _ = if θ ℓ ∈ (π • x.pool).th.dom then
          (if θ ℓ ∈ x.priv ∪ ∅ ∨ θ ℓ ∈ σl.th.dom then (π • x.pool).th.val (θ ℓ) else none)
        else if θ ℓ ∈ (∅ : Finset 𝔸) ∨ θ ℓ ∈ x.park.2.1.dom then none else σl.th.val (θ ℓ)
      rw [Finset.union_empty]
  -- the private copies: the own table loses a lock of `priv`
  have hdirty : ∀ (ℓ₁ : 𝔸) (R₁ : Fml) (p₁ : Part 𝔸 W Fml),
      x'.pool.lk.val ℓ₁ = some (R₁, .free p₁) → ℓ₁ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ₁ p₁) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ' : 𝔸) (R'' : Fml) (p'' : Part 𝔸 W Fml), ℓ' ∈ p₁.2.2.1.dom ∧ ℓ' ∉ x'.priv ∧
        x'.pool.lk.val ℓ' = some (R'', .free p'')) ∨
      ¬ Disjoint (tkn p₁) (tkn x'.park) := by
    intro ℓ₁ R₁ p₁ hl₁ hnp
    have hnp' : ℓ₁ ∉ x.priv := fun h => hnp (Finset.mem_union_left _ h)
    have hne : ℓ₁ ≠ μ ℓ := fun e => hnp' (e ▸ hμℓP)
    rw [hx'lk, FMap.val_erase_of_ne _ hne] at hl₁
    rcases hat.dirty ℓ₁ R₁ p₁ hl₁ hnp' with h | ⟨ℓ', R'', p'', h1, h2, h3⟩ | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨ℓ', R'', p'', h1, fun h => h2 (by
        have h' : ℓ' ∈ x.priv ∪ ∅ := h; rwa [Finset.union_empty] at h'), ?_⟩)
      have hne' : ℓ' ≠ μ ℓ := fun e => h2 (e ▸ hμℓP)
      rw [hx'lk, FMap.val_erase_of_ne _ hne']
      exact h3
    · exact Or.inr (Or.inr h)
  have hdirtyTh : ∀ (b : 𝔸) (Q₁ : Fml) (p₁ : Part 𝔸 W Fml),
      x'.pool.th.val b = some (Q₁, .stopped p₁) → b ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.stop b p₁) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) :=
    fun b Q₁ p₁ hb hnp => hat.dirtyTh b Q₁ p₁ hb (fun h => hnp (Finset.mem_union_left _ h))
  have htk' : Disjoint (tkn g₁') x.env.free := hat.tkFree.mono_left (tkn_subset_of_join hjz)
  have hproph : Proph pre x' := by
    refine ⟨hat.proph.wait, fun b hb h => hat.proph.seen b hb ?_, hat.proph.nodup,
      hat.proph.apart, hat.proph.made⟩
    have h' : b.2 ∈ x.seen ∪ ∅ := h
    rwa [Finset.union_empty] at h'
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat.env]
    exact H.fEq θ hat.fixG o.env (hacc h)
  -- the names that the lazy thread learns are seen
  have hN' : supp (𝔸 := 𝔸) (μ • r) ⊆ x.seen ∪ ∅ := by
    rw [Finset.union_empty]
    have h1 := FMap.supports_val (Tbl.supports_iff.1 (Cfg.supports_tbl hI.seenPool)).1 hxl'
    refine supp_subset (fun π' hπ' => ?_)
    have h2 := congrArg Prod.snd (h1 π' hπ')
    exact LockE.free.inj h2
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p'' : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p'') := fun k v κ' p'' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this
  -- the real move again
  have hbs : BStep M sem ρ s ∅ (supp r) (.node (.destroy ℓ r)) (ρ.setThr s (κ PUnit.unit) p') :=
    BStep.node hs NodeOf.destroy (TAct.destroy ℓ R' r hjp hT₀l hjp')
  have hMv0 : Move sem σr ga (.node (.destroy ℓ r)) (σr.withTbl (σr.toTbl.lkDel ℓ)) ga' :=
    Move.node (EAct.node hplain (TAct.destroy ℓ R' r hjg hσl hjg')) hnew
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) ∅ (supp r) (.node (.destroy ℓ r)) acc
      (ρ.setThr s (κ PUnit.unit) p', ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩
  -- the names of the real state after
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  have hσlk₀ := (Tbl.supports_iff.1 (Cfg.supports_tbl hs₀σ)).1
  have hℓ₀ : ℓ ∈ s₀ := FMap.dom_subset_of_supports hσlk₀ (FMap.mem_dom_of_eq_some hσl)
  have hr₀ : supp (𝔸 := 𝔸) r ⊆ s₀ := by
    have h1 := FMap.supports_val hσlk₀ hσl
    refine supp_subset (fun π' hπ' => ?_)
    exact LockE.free.inj (congrArg Prod.snd (h1 π' hπ'))
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.lkDel ℓ)) :=
    Cfg.supports_withTbl hs₀σ (Tbl.supports_lkDel (Cfg.supports_tbl hs₀σ) hℓ₀)
  obtain ⟨hρ's, -⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have e0 : s₀ ∪ ∅ ∪ (MvLbl.node (Lbl.destroy ℓ r) : MvLbl 𝔸 W Fml Y).given = s₀ := by
    show s₀ ∪ ∅ ∪ supp r = s₀
    rw [Finset.union_empty, Finset.union_eq_left.2 hr₀]
  rw [e0] at hρ's
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸)
      ((ρ.setThr s (κ PUnit.unit) p', ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hs'D : s₀ ⊆ D ∪ supp r ∪ supp z.1 :=
    hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs'θ : ∀ a ∈ s₀, θ a ∈ Dl ∪ supp (𝔸 := 𝔸) (μ • r) ∪ supp (𝔸 := 𝔸) zl.1 := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ a ha))
  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.lkDel ℓ)) σl :=
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
  obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := x.pool.toTbl)
    (k₀ := emp) (k' := x.park) (r' := σ₂'.rest) (g₁' := g₁') (s₁ := μ s) (B' := ∅)
    (N' := supp (μ • r)) H hat hfit hrm hMv0 hF hB hFl OwnKind.plain hstl hna (join_emp _)
    (join_emp _) hprod
    (fun s₀ h => ⟨Cfg.supports_tbl h, by rw [supp_emp]; exact Finset.empty_subset _⟩) rfl
    hsh hacc' hN' (Finset.disjoint_empty_left _) hpool (hkp hpool) (ho' (hkp hpool)) ho rfl
    s₀ hs'D hσ's hq's hs'θ hround hproph hrest htbl hat.restTbl hdirty hdirtyTh hbj htk'
  exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun _ _ _ => rfl, hat''⟩

theorem proof_fty_copy (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtyCaseOk M sem E fz own G Rs F τz d Jr
      (fun θ _ x ℓ _ => θ ℓ ∉ x.priv ∧ ∃ e, x.pool.lk.val (θ ℓ) = some e ∧ e.2.isHeld = false) := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC hat hfit hl hb hacc hMv hF hB htk hJ ho
    hkp ho'
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hT₀ =>
  cases hn
  cases hT₀ with
  | destroy _ R _ hjp hT₀l hjp' =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hplain hT =>
  cases hT with
  | destroy _ R' _ hjg hσl hjg' =>
  rename_i s p p' T₀ κ p₀ g₀
  obtain ⟨hnp, e₀, he₀, hfree⟩ := hC
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hxs : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  -- the real thread is in the rest: the phase is after the result of the round is taken
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  have hph := hat.phase
  rcases hph with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hpool
  -- the two formulas of the lock are the same
  have hRR : R' = R := by
    have h1 : Sub p ga := by
      have := sub_of_slot hat.prodR (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
      rwa [Cfg.part_thr_of hs] at this
    have h2 := cell_full_sub ((Sub.of_join_right hjp).trans h1)
    have h3 := cell_full_sub (Sub.of_join_right hjg)
    rw [h2] at h3
    exact (congrArg LCell.fml (Option.some.inj h3)).symm
  subst hRR
  set π : FinPerm 𝔸 := bdPerm pre with hπ
  have hfix : π (θ ℓ) = θ ℓ := by
    have hseen : x.pool.lk.dom ⊆ x.seen :=
      FMap.dom_subset_of_supports (Tbl.supports_iff.1 (Cfg.supports_tbl hI.seenPool)).1
    have hd : θ ℓ ∈ x.pool.lk.dom := FMap.mem_dom_of_eq_some he₀
    refine bdPerm_apply_of (fun b hb e => ?_) (fun b hb e => ?_)
    · exact Finset.disjoint_left.1 hI.ownWait (Finset.mem_union_left _ hd)
        (e ▸ hat.proph.wait b hb)
    · exact hat.proph.seen b hb (e ▸ hseen hd)
  set μ : FinPerm 𝔸 := π⁻¹ * θ with hμ
  have hπμ : π * μ = θ := by rw [hμ, mul_inv_cancel_left]
  have hμℓ : μ ℓ = θ ℓ := by
    rw [hμ, FinPerm.mul_apply, FinPerm.inv_apply_of_fixes hfix]
  -- the lazy rest is the real rest renamed by `μ`
  have hpl : π • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by
    rw [hμ, mul_smul, ← hpl, inv_smul_smul]
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨.inr .destroy, μ ℓ⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ hs
  -- the own table has the lock, with the entry of the real table renamed
  have hlkR : ((θ • ρ).withTbl (θ • σr).toTbl).lk.val (θ ℓ) = some (θ • (R', LockE.free r)) :=
    FMap.smul_val_of_some θ hσl
  have hxl : x.pool.lk.val (θ ℓ) = some (μ • (R', LockE.free r)) := by
    have e := hat.tbl.lk (θ ℓ)
    rw [hlkR] at e
    have e2 : (π • x.pool).lk.val (θ ℓ) = (x.pool.lk.val (θ ℓ)).map (π • ·) := by
      show (π • x.pool.lk).val (θ ℓ) = _
      rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hfix]
    rw [e2] at e
    cases hx0 : x.pool.lk.val (θ ℓ) with
    | none =>
      rw [hx0] at e
      simp only [Option.map_none] at e
      rw [hx0] at he₀
      cases he₀
    | some e0 =>
      rw [hx0] at e
      simp only [Option.map_some] at e
      rw [hx0] at he₀
      obtain rfl := Option.some.inj he₀
      rw [ite_eq_left (Or.inr (by
        show (π • e0.2).isHeld = false; rw [LockE.smul_isHeld]; exact hfree))] at e
      have e3 := congrArg (fun v => π⁻¹ • v) (Option.some.inj e)
      simp only [inv_smul_smul] at e3
      rw [← e3, hμ, mul_smul]
  have hxl' : x.pool.toTbl.lk.val (μ ℓ) = some (μ • R', LockE.free (μ • r)) := by
    rw [hμℓ]; exact hxl
  -- the lazy step in the own table
  have hjl : Join (μ • p₀) (cell W (μ ℓ) (LCell.full false (μ • R'))) (μ • p) := by
    have := NomSepAlg.join_smul μ hjp
    rwa [smul_cell] at this
  have hjl' : Join (μ • p₀) (μ • r) (μ • p') := NomSepAlg.join_smul μ hjp'
  have hTl : TAct sem x.pool.toTbl (μ • p) (.destroy (μ ℓ) (μ • r))
      (x.pool.toTbl.lkDel (μ ℓ)) (μ • p') := TAct.destroy (μ ℓ) (μ • R') (μ • r) hjl hxl' hjl'
  have hstl : Step M sem (x.pool.withTbl x.pool.toTbl) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (μ s) ∅
      (supp (μ • r)) ((x.pool.withTbl (x.pool.toTbl.lkDel (μ ℓ))).setThr (μ s)
        ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • p')) :=
    Step.destroy htx hTl
  obtain ⟨hprod, hjz⟩ := proof_fty_destroy_prod (σ := x.pool) (g := (SSA.SC.Pool.Env.liberal M sem E F).part x.env)
    ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) hI.prodOk htx hxl' hjl hjl'
  set σ₂' : Cfg 𝔸 S W Fml Y := (x.pool.withTbl (x.pool.toTbl.lkDel (μ ℓ))).setThr (μ s)
    ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • p') with hσ₂'
  set g₁' : Part 𝔸 W Fml := (x.prod.1, x.prod.2.1, x.prod.2.2.1.erase (μ ℓ), x.prod.2.2.2)
    with hg₁'
  have hμℓP : μ ℓ ∉ x.priv := by rw [hμℓ]; exact hnp
  -- the cell, held, is parked
  set c₀ : LCell Fml := LCell.full true (μ • R') with hc₀
  have hg₁c : μ ℓ ∉ g₁'.2.2.1.dom :=
    FMap.not_mem_dom_iff.2 (FMap.val_erase_self x.prod.2.2.1 (μ ℓ))
  have hrs : Slot.rest ∈ σ₂'.slots := Cfg.rest_mem_slots
  obtain ⟨Rm, hRm, hjRm⟩ := hprod.take hrs
  change Join σ₂'.rest Rm g₁' at hjRm
  have hrc : μ ℓ ∉ σ₂'.rest.2.2.1.dom := fun h => hg₁c (by
    have e : g₁'.2.2.1.dom = σ₂'.rest.2.2.1.dom ∪ Rm.2.2.1.dom :=
      FMap.join_dom (part_join_iff.1 hjRm).2.2.1
    rw [e]
    exact Finset.mem_union_left _ h)
  have hkc : μ ℓ ∉ x.park.2.2.1.dom := fun h => by
    obtain ⟨r₀, hr₀⟩ := hI.parkRest
    apply hrc
    have e : x.pool.rest.2.2.1.dom = r₀.2.2.1.dom ∪ x.park.2.2.1.dom :=
      FMap.join_dom (part_join_iff.1 hr₀).2.2.1
    show μ ℓ ∈ x.pool.rest.2.2.1.dom
    rw [e]
    exact Finset.mem_union_right _ h
  set r' : Part 𝔸 W Fml := (σ₂'.rest.1, σ₂'.rest.2.1, σ₂'.rest.2.2.1.insert (μ ℓ) c₀,
    σ₂'.rest.2.2.2) with hr'
  set k' : Part 𝔸 W Fml := (x.park.1, x.park.2.1, x.park.2.2.1.insert (μ ℓ) c₀, x.park.2.2.2)
    with hk'
  set g₁'' : Part 𝔸 W Fml := (g₁'.1, g₁'.2.1, g₁'.2.2.1.insert (μ ℓ) c₀, g₁'.2.2.2) with hg₁''
  have hjr : Join σ₂'.rest (cell W (μ ℓ) c₀) r' := join_cell_of_not_mem c₀ hrc
  have hjk : Join x.park (cell W (μ ℓ) c₀) k' := join_cell_of_not_mem c₀ hkc
  have hjg₁ : Join g₁' (cell W (μ ℓ) c₀) g₁'' := join_cell_of_not_mem c₀ hg₁c
  have hprod' : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
      (σ₂'.setRest r').slots g₁'' := by
    obtain ⟨u, hu, hu'⟩ := join_xchg hjRm hjg₁
    obtain rfl := join_func hjr hu
    rw [Cfg.part_setRest, Cfg.slots_setRest]
    exact BigJoin.replace hrs hRm hu'
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨σ₂'.setRest r', g₁'', x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅, k'⟩ with hx'
  have hx'lk : x'.pool.lk = x.pool.lk.erase (μ ℓ) := rfl
  have hxc : x.prod.2.2.1.val (μ ℓ) = some (LCell.full false (μ • R')) :=
    cell_full_sub (Sub.of_join_right hjz)
  -- the part shown does not change: the cell, shown as held, is now held in the product
  have hsh : (LzSt.shown x') = (LzSt.shown x) := by
    show markHeld (((x.pool.lk.erase (μ ℓ)).dom \ (x.priv ∪ ∅)).filter fun n =>
        ((x.pool.lk.erase (μ ℓ)).val n).map (fun e => e.2.isHeld) = some false)
        (stripTok (x.priv ∪ ∅) g₁'') = markHeld ((x.pool.lk.dom \ x.priv).filter fun n =>
        (x.pool.lk.val n).map (fun e => e.2.isHeld) = some false) (stripTok x.priv x.prod)
    rw [Finset.union_empty]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    refine FMap.ext_val (funext fun n => ?_)
    show (if n ∈ _ then _ else _) = (if n ∈ _ then _ else _)
    by_cases hn : n = μ ℓ
    · subst hn
      have h1 : μ ℓ ∉ ((x.pool.lk.erase (μ ℓ)).dom \ x.priv).filter fun n =>
          ((x.pool.lk.erase (μ ℓ)).val n).map (fun e => e.2.isHeld) = some false := by
        simp
      have h2 : μ ℓ ∈ (x.pool.lk.dom \ x.priv).filter fun n =>
          (x.pool.lk.val n).map (fun e => e.2.isHeld) = some false := by
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        refine ⟨⟨FMap.mem_dom_of_eq_some hxl', hμℓP⟩, ?_⟩
        rw [hxl']; rfl
      rw [ite_eq_right h1, ite_eq_left h2]
      show (if μ ℓ ∈ x.priv then none else (g₁'.2.2.1.insert (μ ℓ) c₀).val (μ ℓ)) =
        ((if μ ℓ ∈ x.priv then none else x.prod.2.2.1.val (μ ℓ))).map _
      rw [ite_eq_right hμℓP, ite_eq_right hμℓP, FMap.val_insert_self, hxc]
      rfl
    · have h1 : n ∈ ((x.pool.lk.erase (μ ℓ)).dom \ x.priv).filter (fun n =>
          ((x.pool.lk.erase (μ ℓ)).val n).map (fun e => e.2.isHeld) = some false) ↔
          n ∈ (x.pool.lk.dom \ x.priv).filter fun n =>
          (x.pool.lk.val n).map (fun e => e.2.isHeld) = some false := by
        simp only [Finset.mem_filter, Finset.mem_sdiff, FMap.dom_erase, Finset.mem_erase,
          FMap.val_erase_of_ne _ hn]
        simp [hn]
      have h2 : (stripTok x.priv g₁'').2.2.1.val n = (stripTok x.priv x.prod).2.2.1.val n := by
        show (if n ∈ x.priv then none else (g₁'.2.2.1.insert (μ ℓ) c₀).val n) =
          (if n ∈ x.priv then none else x.prod.2.2.1.val n)
        rw [FMap.val_insert_of_ne _ hn]
        show _ = (if n ∈ x.priv then none else x.prod.2.2.1.val n)
        rw [show g₁'.2.2.1.val n = x.prod.2.2.1.val n from FMap.val_erase_of_ne _ hn]
      simp only [h1, h2]
  -- the real rest after
  have hπμs : π (μ s) = θ s := by rw [← FinPerm.mul_apply, hπμ]
  have he2 : π • (((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y),
      μ • p') = θ • (κ PUnit.unit, p') := by
    show (π • (μ • κ (μ⁻¹ • PUnit.unit)), π • (μ • p')) = (θ • κ PUnit.unit, θ • p')
    refine Prod.ext ?_ ?_
    · show π • μ • κ (μ⁻¹ • PUnit.unit) = θ • κ PUnit.unit
      rw [← mul_smul, hπμ]
    · show π • μ • p' = θ • p'
      rw [← mul_smul, hπμ]
  have hrest : BackPool π σl x' (θ • ρ.setThr s (κ PUnit.unit) p') := by
    refine ⟨?_, hat.rest.tok, hat.rest.out, ?_⟩
    · show θ • (ρ.pool.insert s (κ PUnit.unit, p')) =
        π • (x.pool.pool.insert (μ s) ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit, μ • p'))
      rw [FMap.smul_insert, FMap.smul_insert, hpl, hπμs, he2]
    · obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat.rest.rest
      obtain ⟨u, hu, hu'⟩ := join_assoc hr₀ hjr
      obtain rfl := join_func hjk hu
      refine ⟨r₀, ph, hu', ?_, hrr⟩
      show BigJoin _ (x.pool.th.dom.filter fun a => a ∉ x.priv ∪ ∅ ∧ a ∉ σl.th.dom) ph
      rw [Finset.union_empty]
      exact hph
  -- the real table after: the lock leaves the two tables
  have hθk' : θ ℓ ∈ k'.2.2.1.dom := by
    show θ ℓ ∈ (x.park.2.2.1.insert (μ ℓ) c₀).dom
    rw [FMap.dom_insert, hμℓ]; exact Finset.mem_insert_self _ _
  have htbl : BackTbl π ∅ σl x'
      ((θ • ρ.setThr s (κ PUnit.unit) p').withTbl
        (θ • σr.withTbl (σr.toTbl.lkDel ℓ)).toTbl) := by
    refine ftf_backTbl_update_at hat.tbl hfix
      (fun n hn => by
        show (x.pool.lk.erase (μ ℓ)).val n = _
        rw [hμℓ]; exact FMap.val_erase_of_ne _ hn)
      (fun n _ => rfl)
      (fun n _ => by
        show n ∈ x.priv ∪ ∅ ↔ n ∈ x.priv
        rw [Finset.union_empty])
      (fun n hn => by
        show n ∈ (x.park.2.2.1.insert (μ ℓ) c₀).dom ↔ _
        rw [FMap.dom_insert, Finset.mem_insert, hμℓ]
        simp [hn])
      (fun n _ => Iff.rfl)
      (fun n hn => by
        show (θ • σr.toTbl.lkDel ℓ).lk.val n = (θ • σr.toTbl).lk.val n
        rw [Tbl.smul_lkDel]
        exact FMap.val_erase_of_ne _ hn)
      (fun n _ => rfl) ?_ ?_
    · have h1 : (π • x'.pool).lk.val (θ ℓ) = none := by
        show (π • (x.pool.lk.erase (μ ℓ))).val (θ ℓ) = none
        rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hfix, ← hμℓ, FMap.val_erase_self]
        rfl
      show (θ • σr.toTbl.lkDel ℓ).lk.val (θ ℓ) = _
      rw [lkDel_smul_self, h1]
      dsimp only
      rw [ite_eq_left (Or.inr hθk')]
    · refine (hat.tbl.th (θ ℓ)).trans ?_
      show _ = if θ ℓ ∈ (π • x.pool).th.dom then
          (if θ ℓ ∈ x.priv ∪ ∅ ∨ θ ℓ ∈ σl.th.dom then (π • x.pool).th.val (θ ℓ) else none)
        else if θ ℓ ∈ (∅ : Finset 𝔸) ∨ θ ℓ ∈ x.park.2.1.dom then none else σl.th.val (θ ℓ)
      rw [Finset.union_empty]
  -- the private copies: the own table loses a copy, whose cell is now parked
  have hdirty : ∀ (ℓ₁ : 𝔸) (R₁ : Fml) (p₁ : Part 𝔸 W Fml),
      x'.pool.lk.val ℓ₁ = some (R₁, .free p₁) → ℓ₁ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ₁ p₁) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ' : 𝔸) (R'' : Fml) (p'' : Part 𝔸 W Fml), ℓ' ∈ p₁.2.2.1.dom ∧ ℓ' ∉ x'.priv ∧
        x'.pool.lk.val ℓ' = some (R'', .free p'')) ∨
      ¬ Disjoint (tkn p₁) (tkn x'.park) := by
    intro ℓ₁ R₁ p₁ hl₁ hnp₁
    have hnp' : ℓ₁ ∉ x.priv := fun h => hnp₁ (Finset.mem_union_left _ h)
    have hne : ℓ₁ ≠ μ ℓ := fun e => by
      rw [e, hx'lk, FMap.val_erase_self] at hl₁
      cases hl₁
    rw [hx'lk, FMap.val_erase_of_ne _ hne] at hl₁
    rcases hat.dirty ℓ₁ R₁ p₁ hl₁ hnp' with h | ⟨ℓ', R'', p'', h1, h2, h3⟩ | h
    · exact Or.inl h
    · by_cases hℓ' : ℓ' = μ ℓ
      · refine Or.inr (Or.inr (Finset.not_disjoint_iff.2 ⟨μ ℓ, ?_, ?_⟩))
        · rw [← hℓ']; simp [tkn, h1]
        · show μ ℓ ∈ tkn k'
          simp [tkn, k']
      · refine Or.inr (Or.inl ⟨ℓ', R'', p'', h1, fun h => h2 (by
          have h' : ℓ' ∈ x.priv ∪ ∅ := h; rwa [Finset.union_empty] at h'), ?_⟩)
        rw [hx'lk, FMap.val_erase_of_ne _ hℓ']
        exact h3
    · exact Or.inr (Or.inr fun hd => h (hd.mono_right (tkn_subset_of_join hjk)))
  have hdirtyTh : ∀ (b : 𝔸) (Q₁ : Fml) (p₁ : Part 𝔸 W Fml),
      x'.pool.th.val b = some (Q₁, .stopped p₁) → b ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.stop b p₁) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) :=
    fun b Q₁ p₁ hb hnp => hat.dirtyTh b Q₁ p₁ hb (fun h => hnp (Finset.mem_union_left _ h))
  have htk' : Disjoint (tkn g₁'') x.env.free := by
    have e1 := tkn_join hjg₁
    have e2 : tkn x.prod = tkn g₁' ∪ tkn (cell W (μ ℓ) (LCell.full false (μ • R'))) := tkn_join hjz
    rw [tkn_cell] at e1 e2
    have h := hat.tkFree
    rw [e2] at h
    rw [e1]; exact h
  have hproph : Proph pre x' := by
    refine ⟨hat.proph.wait, fun b hb h => hat.proph.seen b hb ?_, hat.proph.nodup,
      hat.proph.apart, hat.proph.made⟩
    have h' : b.2 ∈ x.seen ∪ ∅ := h
    rwa [Finset.union_empty] at h'
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat.env]
    exact H.fEq θ hat.fixG o.env (hacc h)
  -- the names that the lazy thread learns are seen
  have hN' : supp (𝔸 := 𝔸) (μ • r) ⊆ x.seen ∪ ∅ := by
    rw [Finset.union_empty]
    have h1 := FMap.supports_val (Tbl.supports_iff.1 (Cfg.supports_tbl hI.seenPool)).1 hxl'
    refine supp_subset (fun π' hπ' => ?_)
    have h2 := congrArg Prod.snd (h1 π' hπ')
    exact LockE.free.inj h2
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p'' : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p'') := fun k v κ' p'' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this
  -- the real move again
  have hbs : BStep M sem ρ s ∅ (supp r) (.node (.destroy ℓ r)) (ρ.setThr s (κ PUnit.unit) p') :=
    BStep.node hs NodeOf.destroy (TAct.destroy ℓ R' r hjp hT₀l hjp')
  have hMv0 : Move sem σr ga (.node (.destroy ℓ r)) (σr.withTbl (σr.toTbl.lkDel ℓ)) ga' :=
    Move.node (EAct.node hplain (TAct.destroy ℓ R' r hjg hσl hjg')) hnew
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) ∅ (supp r) (.node (.destroy ℓ r)) acc
      (ρ.setThr s (κ PUnit.unit) p', ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩
  -- the names of the real state after
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  have hσlk₀ := (Tbl.supports_iff.1 (Cfg.supports_tbl hs₀σ)).1
  have hℓ₀ : ℓ ∈ s₀ := FMap.dom_subset_of_supports hσlk₀ (FMap.mem_dom_of_eq_some hσl)
  have hr₀ : supp (𝔸 := 𝔸) r ⊆ s₀ := by
    have h1 := FMap.supports_val hσlk₀ hσl
    refine supp_subset (fun π' hπ' => ?_)
    exact LockE.free.inj (congrArg Prod.snd (h1 π' hπ'))
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.lkDel ℓ)) :=
    Cfg.supports_withTbl hs₀σ (Tbl.supports_lkDel (Cfg.supports_tbl hs₀σ) hℓ₀)
  obtain ⟨hρ's, -⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have e0 : s₀ ∪ ∅ ∪ (MvLbl.node (Lbl.destroy ℓ r) : MvLbl 𝔸 W Fml Y).given = s₀ := by
    show s₀ ∪ ∅ ∪ supp r = s₀
    rw [Finset.union_empty, Finset.union_eq_left.2 hr₀]
  rw [e0] at hρ's
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸)
      ((ρ.setThr s (κ PUnit.unit) p', ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hs'D : s₀ ⊆ D ∪ supp r ∪ supp z.1 :=
    hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs'θ : ∀ a ∈ s₀, θ a ∈ Dl ∪ supp (𝔸 := 𝔸) (μ • r) ∪ supp (𝔸 := 𝔸) zl.1 := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ a ha))
  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.lkDel ℓ)) σl :=
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
  obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := x.pool.toTbl)
    (k₀ := cell W (μ ℓ) c₀) (k' := k') (r' := r') (g₁' := g₁'') (s₁ := μ s) (B' := ∅)
    (N' := supp (μ • r)) H hat hfit hrm hMv0 hF hB hFl (OwnKind.destroy hxl' hμℓP htx) hstl hna hjr hjk
    hprod'
    (fun s₀ h => by
      refine ⟨Cfg.supports_tbl h, ?_⟩
      have hlk₀ := (Tbl.supports_iff.1 (Cfg.supports_tbl h)).1
      rw [supp_cell]
      refine Finset.insert_subset (FMap.dom_subset_of_supports hlk₀ (FMap.mem_dom_of_eq_some hxl'))
        ?_
      have h1 := FMap.supports_val hlk₀ hxl'
      exact supp_subset (fun π' hπ' => congrArg Prod.fst (h1 π' hπ'))) rfl
    hsh hacc' hN' (Finset.disjoint_empty_left _) hpool (hkp hpool) (ho' (hkp hpool)) ho rfl
    s₀ hs'D hσ's hq's hs'θ hround hproph hrest htbl hat.restTbl hdirty hdirtyTh hbj htk'
  exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun _ _ _ => rfl, hat''⟩

end

end SSA.V13afee2b.SC.Pool
