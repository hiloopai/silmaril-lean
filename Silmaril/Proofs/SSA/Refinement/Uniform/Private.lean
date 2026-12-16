module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Replacement

/-!
# The observer never learns the fresh key in a projected round

Adapted from Silmaril’s `PoolTraces.Uniformity` for the local writer.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

variable {E : Obs} [MulAction (FinPerm ℤ) E.Q] {q q' : E.Q} {D D' : Finset ℤ}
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
  exact ⟨hm.pool_eq.symm ▸ h.here, h.held, hD h.key, hD h.prev, hd h.zero, hK.env,
    hc.supports hK.pool ((MvLbl.supports_iff.1 hl).trans hsmall), hs.mono (Finset.coe_subset.2 hsmall)⟩

theorem clean_here (σ : ConfigO) (t : ℤ) (p : Share) :
    (clean σ t p).pool.val t = some (⊥, (emp, p.2)) := FMap.val_insert_self _ _ _

theorem Private.issue {d : Code Output} (hK : Known E D σ q) (ht : σ.pool.val t = some (d, p))
    (hl : l ∈ D) (h0 : 0 ∈ D) (hk : k ∉ D) :
    Private E (insert k D) (σ.setThr t c (issued k (i, .inr l), p.2)) q t c
      (issued k (i, .inr l), p.2) k l i := by
  have hc : clean (σ.setThr t c (issued k (i, .inr l), p.2)) t (issued k (i, .inr l), p.2) =
      σ.setThr t ⊥ (emp, p.2) := by rw [clean, Cfg.setThr_setThr]
  obtain ⟨hi, _, hpart⟩ := Cfg.supports_thr hK.pool ht
  refine ⟨FMap.val_insert_self _ _ _, rfl, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hl, ?_, ?_⟩
  · rwa [Finset.erase_insert hk]
  rw [Finset.erase_insert hk, hc]
  exact ⟨hK.env, Cfg.supports_setThr hK.pool hi (fun _ _ => Tree.smul_bot _) (by
    intro π hπ
    have hp := congrArg Prod.snd ((supports_iff_supp.mpr hpart) π hπ)
    exact Prod.ext (NomSepAlg.smul_emp π) hp), hK.state⟩

/-- Changing the active slot before a fork has no effect on its result.
Changing the child slot afterwards changes only the child's part. -/
theorem spawned_edit (hne : b ≠ t) (d : Code Output) (s x y : Share) :
    (spawned σ t b x c pp).setThr b ⊥ y = spawned (σ.setThr t d s) t b y c pp := by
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
    (hb : b ∉ D) (hj : Join (parentPart p) (hdl World b 0) pp) :
    Private E (insert b D) (spawned σ t b (ticket k (i, .inr l), emp) finish pp)
      q b ⊥ (ticket k (i, .inr l), emp) k l i := by
  have hd : D.erase k ⊆ (insert b D).erase k := Finset.erase_subset_erase k (Finset.subset_insert _ _)
  let s := (insert b D).erase k
  have hbs : b ∈ s := Finset.mem_erase.2 ⟨fun e => hb (e.symm ▸ h.key), Finset.mem_insert_self _ _⟩
  obtain ⟨ht, _, hpt⟩ := Cfg.supports_thr h.known.pool (clean_here σ t p)
  have hne : b ≠ t := fun e => hb (e.symm ▸ Finset.mem_of_mem_erase ht)
  have hz : Supports (↑s : Set ℤ) (0 : ℤ) := fun _ hp => hp _ (hd h.zero)
  have same : supp (𝔸 := ℤ) (parentPart p) = supp ((emp : World), p.2) := by
    simp only [parentPart, supp_prod, supp_world]
    rfl
  have hp : Supports (↑s : Set ℤ) pp := by
    apply supports_iff_supp.2
    rw [part_W1 w1 _ _ _ hj, same, supp_hdl, supp_name]
    exact Finset.union_subset (hpt.trans hd) (Finset.insert_subset hbs (Finset.singleton_subset_iff.2 (hd h.zero)))
  have hK := h.known.mono hd
  have hc := Cfg.supports_setThr (c := ⊥) (p := emp) hK.pool hbs (fun _ _ => Tree.smul_bot _)
    (fun π _ => NomSepAlg.smul_emp π)
  have hT := Tbl.supports_thIns (e := (0, ThrE.running)) (Cfg.supports_tbl hK.pool) hbs
    (fun π hπ => Prod.ext (hz π hπ) rfl)
  have hnew : Supports (↑s : Set ℤ) (spawned (clean σ t p) t b emp finish pp) :=
    Cfg.supports_setTok (Cfg.supports_setThr (Cfg.supports_withTbl hc hT) (hd ht) supFinish hp) hbs hz
  refine ⟨?_, rfl, Finset.mem_insert_of_mem h.key, Finset.mem_insert_of_mem h.prev, hd h.zero,
    hK.env, ?_, hK.state⟩
  · simp [spawned, Cfg.setTok, Cfg.setThr, Cfg.withTbl, hne]
  unfold clean
  rw [spawned_edit hne ⊥ (emp, p.2)]
  exact hnew

theorem return_edit (hne : t ≠ b) (x : Output) (r : Share) :
    ((σ.dropThr b).putOut b x r).setThr t c p = ((σ.setThr t c p).dropThr b).putOut b x r := by
  rw [Cfg.dropThr_setThr _ hne]
  rfl

theorem Private.ret (h : Private E D σ q t ⊥ p k l i) (hne : t ≠ b)
    (ht : σ.pool.val b = some (finish, pp)) :
    Private E D ((σ.dropThr b).putOut b (.inr ()) pp) q t ⊥ p k l i := by
  have hb : (clean σ t p).pool.val b = some (finish, pp) :=
    (FMap.val_insert_of_ne _ hne.symm _).trans ht
  obtain ⟨hbs, _, hpart⟩ := Cfg.supports_thr h.known.pool hb
  refine ⟨(FMap.val_erase_of_ne _ hne).trans h.here, h.held, h.key, h.prev, h.zero,
    h.known.env, ?_, h.known.state⟩
  unfold clean
  rw [return_edit hne]
  exact Cfg.supports_putOut (Cfg.supports_dropThr h.known.pool hbs) hbs (fun _ _ => rfl)
    (supports_iff_supp.2 hpart)

end Proofs

end SSA.Refinement.Uniform
