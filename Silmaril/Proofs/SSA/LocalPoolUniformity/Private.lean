module

public import Silmaril.Proofs.SSA.LocalPoolUniformity.Replacement

/-! The named environment cannot use the hidden key before or after the fork. -/

@[expose] public section

namespace SSA.LocalPoolUniformity.Proofs

open SSA Nom SepAlg SSA.Pool Pool.PoolTraces.Uniformity
open scoped Pointwise ProdAlg

variable {E : Test} [MulAction (FinPerm ℤ) E.Q] {q q' : E.Q} {D D' : Finset ℤ}
    {σ τ : ConfigO} {c : Code Output} {t b k l : ℤ} {p pp z : Share} {i : ℕ} {r : Rank}

abbrev finish : Code Output := Tree.ret (.inr ())

theorem supFinish {s : Set ℤ} : Supports s finish := fun π _ => Tree.smul_ret π _

theorem Private.move (h : Private E D σ q t c p k l i)
    {A N lab acc} (he : E.move q A N lab acc q') (hm : Move sem σ (E.part q) lab τ (E.part q'))
    (hD : D ⊆ D') (ha : A ⊆ D') (hk : k ∉ A) : Private E D' τ q' t c p k l i := by
  have hc : Move sem (clean σ t p) (E.part q) lab (clean τ t p) (E.part q') :=
    hm.setThr (FMap.mem_dom_of_eq_some h.here) _ _
  have hd : D.erase k ⊆ D'.erase k := Finset.erase_subset_erase k hD
  have hsmall : D.erase k ∪ A ∪ lab.given ⊆ D'.erase k :=
    Finset.union_subset (Finset.union_subset hd (fun _ hx =>
      Finset.mem_erase.2 ⟨fun e => hk (e ▸ hx), ha hx⟩)) ((hc.given_subset h.known.pool).trans hd)
  obtain ⟨hs, hl⟩ := h.known.env.made _ _ _ _ _ _ _ subset_rfl h.known.state he
  have hK := h.known.mono hd
  exact ⟨hm.pool_eq.symm ▸ h.here, h.held, hD h.key, hD h.prev, hK.env,
    hc.supports hK.pool ((MvLbl.supports_iff.1 hl).trans hsmall), hs.mono (Finset.coe_subset.2 hsmall)⟩

theorem clean_here (σ : ConfigO) (t : ℤ) (p : Share) :
    (clean σ t p).pool.val t = some (waiting, (emp, p.2)) := FMap.val_insert_self _ _ _

theorem Private.issue {d : Code Output} (hK : Known E D σ q) (ht : σ.pool.val t = some (d, p))
    (hl : l ∈ D) (hk : k ∉ D) :
    Private E (insert k D) (σ.setThr t c (issued k (i, .inr l), p.2)) q t c
      (issued k (i, .inr l), p.2) k l i := by
  obtain ⟨hi, _, hpart⟩ := Cfg.supports_thr hK.pool ht
  refine ⟨FMap.val_insert_self _ _ _, rfl, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hl, ?_⟩
  unfold clean
  rw [Finset.erase_insert hk, Cfg.setThr_setThr]
  exact ⟨hK.env, Cfg.supports_setThr hK.pool hi (fun _ _ => renWait)
    (supports_iff_supp.2 ((suppParent none p).trans hpart)), hK.state⟩

/-- Changing the active slot before a fork has no effect on its result.
Changing the child slot afterwards changes only the child's part. -/
theorem spawned_edit (hne : b ≠ t) (d : Code Output) (s x y : Share) :
    (spawned σ t b x c pp).setThr b waiting y = spawned (σ.setThr t d s) t b y c pp := by
  unfold spawned Cfg.setThr Cfg.setTok Cfg.withTbl
  congr 1
  apply FMap.ext_val
  funext a
  by_cases h₁ : a = b
  · subst a; simp [hne]
  by_cases h₂ : a = t
  · subst a; simp [Ne.symm hne]
  simp [h₁, h₂]

theorem Private.park (h : Private E D σ q t (park k finish) p k l i)
    (hb : b ∉ D) (hj : Join (parentPart p) (hdl World b done) pp) :
    Private E (insert b D) (spawned σ t b (ticket k (i, .inr l) none, emp) finish pp)
      q b waiting (ticket k (i, .inr l) none, emp) k l i := by
  have hd : D.erase k ⊆ (insert b D).erase k := Finset.erase_subset_erase k (Finset.subset_insert _ _)
  let s := (insert b D).erase k
  have hbs : b ∈ s := Finset.mem_erase.2 ⟨fun e => hb (e.symm ▸ h.key), Finset.mem_insert_self _ _⟩
  obtain ⟨ht, _, hpt⟩ := Cfg.supports_thr h.known.pool (clean_here σ t p)
  have hne : b ≠ t := fun e => hb (e.symm ▸ Finset.mem_of_mem_erase ht)
  have hz : Supports (↑s : Set ℤ) done := fun _ _ => rfl
  have hp : Supports (↑s : Set ℤ) pp := by
    apply supports_iff_supp.2
    rw [part_W1 w1 _ _ _ hj, supp_hdl, suppDone]
    exact Finset.union_subset ((suppParent _ (emp, p.2)).trans (hpt.trans hd))
      (Finset.insert_subset hbs (Finset.empty_subset _))
  have hK := h.known.mono hd
  have hc := Cfg.supports_setThr (c := waiting) (p := emp) hK.pool hbs (fun _ _ => renWait)
    (fun π _ => NomSepAlg.smul_emp π)
  have hT := Tbl.supports_thIns (e := (done, ThrE.running)) (Cfg.supports_tbl hK.pool) hbs
    (fun π hπ => Prod.ext (hz π hπ) rfl)
  have hnew : Supports (↑s : Set ℤ) (spawned (clean σ t p) t b emp finish pp) :=
    Cfg.supports_setTok (Cfg.supports_setThr (Cfg.supports_withTbl hc hT) (hd ht) supFinish hp) hbs hz
  refine ⟨?_, rfl, Finset.mem_insert_of_mem h.key, Finset.mem_insert_of_mem h.prev,
    hK.env, ?_, hK.state⟩
  · simp [spawned, Cfg.setTok, Cfg.setThr, Cfg.withTbl, hne]
  unfold clean
  rw [spawned_edit hne waiting (emp, p.2)]
  exact hnew

theorem return_edit (hne : t ≠ b) (x : Output) (r : Share) :
    ((σ.dropThr b).putOut b x r).setThr t c p = ((σ.setThr t c p).dropThr b).putOut b x r := by
  rw [Cfg.dropThr_setThr _ hne]
  rfl

theorem Private.ret (h : Private E D σ q t waiting p k l i) (hne : t ≠ b)
    (ht : σ.pool.val b = some (finish, pp)) :
    Private E D ((σ.dropThr b).putOut b (.inr ()) pp) q t waiting p k l i := by
  have hb : (clean σ t p).pool.val b = some (finish, pp) :=
    (FMap.val_insert_of_ne _ hne.symm _).trans ht
  obtain ⟨hbs, _, hpart⟩ := Cfg.supports_thr h.known.pool hb
  refine ⟨(FMap.val_erase_of_ne _ hne).trans h.here, h.held, h.key, h.prev,
    h.known.env, ?_, h.known.state⟩
  unfold clean
  rw [return_edit hne]
  exact Cfg.supports_putOut (Cfg.supports_dropThr h.known.pool hbs) hbs (fun _ _ => rfl)
    (supports_iff_supp.2 hpart)

end SSA.LocalPoolUniformity.Proofs
