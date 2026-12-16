module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Private
public import Silmaril.Proofs.SSA.Refinement.Uniform.Countable

/-!
# Replaying the parked child and all named observer moves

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

variable {E : Obs} [MulAction (FinPerm ℤ) E.Q] {q : E.Q} {D : Finset ℤ}
    {σ τ : ConfigO} {c : Code Output} {t b k l : ℤ} {p pp z : Share} {i : ℕ} {r : Rank}
    {s s' u : St E}

def Shape (σ : ConfigO) (t k : ℤ) (c : Code Output) (p : Share) : Prop :=
  (c = park k finish ∧ Active σ t c p) ∨
  (c = ⊥ ∧ ∀ b d pp, σ.pool.val b = some (d, pp) → d = ⊥ ∨ d = finish)

theorem keepBot (h : σ.pool.val t = some (c, p)) {d : Code Output}
    (hb : c = ⊥ → d = ⊥) (p' : Share) (hit : σ.AtBot) : (σ.setThr t d p').AtBot := by
  obtain ⟨s, r, e⟩ := hit
  by_cases eq : s = t
  · subst s
    have ed := hb (Prod.mk.inj (Option.some.inj (h.symm.trans e))).1
    subst d
    exact ⟨_, _, FMap.val_insert_self _ _ _⟩
  · exact ⟨s, r, (FMap.val_insert_of_ne _ eq _).trans e⟩

theorem Active.ofPool (h : Active σ t c p) (he : τ.pool = σ.pool) : Active τ t c p :=
  ⟨he.symm ▸ h.here, fun b hb d x h' => h.rest b hb d x (he ▸ h')⟩

theorem Shape.ofPool (h : Shape σ t k c p) (he : τ.pool = σ.pool) : Shape τ t k c p := by
  rcases h with ⟨eq, h⟩ | ⟨eq, h⟩
  · exact .inl ⟨eq, h.ofPool he⟩
  · exact .inr ⟨eq, fun b d x h' => h b d x (he ▸ h')⟩

theorem hiddenSpawn (h : Active σ t finish pp) : Shape σ b k ⊥ p := by
  refine .inr ⟨rfl, fun a d r ha => ?_⟩
  by_cases he : a = t
  · subst a
    exact .inr (Prod.mk.inj (Option.some.inj (ha.symm.trans h.here))).1
  · exact .inl (h.rest a he d r ha)

/-- The two pools differ only in the world component of one live thread. -/
inductive Hidden (E : Obs) [MulAction (FinPerm ℤ) E.Q] (r : Rank) : St E → St E → Prop
  | mk {D σ q t c p k l i : _} : Private E D σ q t c p k l i → Shape σ t k c p →
      Hidden E r (D, σ, q) (D, patched σ t c p k i r, q)

theorem unionSupp {w : World} (hw : supp (𝔸 := ℤ) w ⊆ D) (N : Finset ℤ) :
    D ∪ N ∪ supp w = D ∪ N := Finset.union_eq_left.2 (hw.trans Finset.subset_union_left)

theorem Hidden.move (h : Hidden E r s u) {acc} (hm : (limited E r).move s acc s') :
    ∃ u', (sys machine sem E).move u acc u' ∧ Hidden E r s' u' := by
  cases h with
  | @mk D σ q t c p k l i hp hsh =>
    obtain ⟨hm, hb, hb'⟩ := hm
    cases hm with
    | @mk _ _ τ _ q' A N lab z hf he hM hf' hd =>
      obtain ⟨w, hfit, hz, hw⟩ := hp.fit hf (hb _ hf)
      have hkey : k ∉ A := fun h => Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hp.key)
      have hp' := hp.move he hM (D' := D ∪ N ∪ supp z.1)
        (Finset.subset_union_left.trans Finset.subset_union_left)
        ((hp.known.env.known _ _ _ _ _ _ he).trans (Finset.subset_union_right.trans Finset.subset_union_left))
        hkey
      obtain ⟨z', hf'⟩ := hf'
      obtain ⟨_, hf'', _⟩ := hp'.fit hf' (hb' _ hf')
      refine ⟨_, ?_, .mk hp' (hsh.ofPool hM.pool_eq)⟩
      have hj : Disjoint A (D ∪ supp w) := by
        rw [Finset.union_eq_left.2 hw]
        exact (Finset.disjoint_union_right.1 hd).1
      rw [unionSupp hz, ←unionSupp hw]
      exact .mk hfit he (hM.setThr (FMap.mem_dom_of_eq_some hp.here) _ _) ⟨_, hf''⟩ hj

theorem Hidden.step (h : Hidden E r s u) (hs : (limited E r).step s s') :
    ∃ u', (sys machine sem E).step u u' ∧ Hidden E r s' u' := by
  cases h with
  | @mk D σ q t c p k l i hp hsh =>
    obtain ⟨hs, hb, _⟩ := hs
    cases hs with
    | @mk _ _ τ _ b B N z hf hs hd =>
      obtain ⟨w, hfit, hz, hw⟩ := hp.fit hf (hb _ hf)
      have hd' : Disjoint B (D ∪ supp w) := by
        rw [Finset.union_eq_left.2 hw]
        exact (Finset.disjoint_union_right.1 hd).1
      rw [unionSupp hz]
      rcases hsh with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · obtain ⟨a, pp, _, rfl, rfl, hap, hao, hth, hat, hj, rfl, _⟩ := parkInv h hp.held hf hs
        have hne : a ≠ t := fun e => hap (e.symm ▸ FMap.mem_dom_of_eq_some h.here)
        have ha : a ∉ D := Finset.disjoint_singleton_left.1 (Finset.disjoint_union_right.1 hd).1
        rw [Finset.union_singleton]
        refine ⟨_, ?_, .mk (hp.park ha hj) (hiddenSpawn (h.spawn _ _))⟩
        let p' : Share := (bundle k (i, .inl r) (count p), p.2)
        have ha' : a ∉ (patched σ t (park k finish) p k i r).pool.dom := by
          simp [patched, Cfg.setThr, hne, hap]
        have hh := parkStep (h.set (park k finish) p') rfl hfit ha' hao hth hat hj
        unfold patched
        rw [spawned_edit hne (park k finish) p', ←Finset.union_singleton, ←unionSupp hw]
        exact .mk hfit hh hd'
      · obtain ⟨⟨d, pp⟩, ht⟩ := FMap.mem_dom_iff.1 hs.mem_pool
        rcases h _ _ _ ht with rfl | rfl
        · exact (noWait hs ht).elim
        have hn : t ≠ b := fun he => noWait hs (he ▸ hp.here)
        obtain ⟨rfl, rfl, rfl⟩ := hs.ret_inv ht
        rw [Finset.union_empty]
        have hsh : Shape ((σ.dropThr b).putOut b (.inr ()) pp) t k ⊥ p := by
          refine .inr ⟨rfl, fun a d x h' => ?_⟩
          by_cases he : a = b
          · subst a
            rw [show ((σ.dropThr b).putOut b _ pp).pool.val b = none from FMap.val_erase_self _ _] at h'
            cases h'
          · exact h a d x ((FMap.val_erase_of_ne _ he).symm.trans h')
        refine ⟨_, ?_, .mk (hp.ret hn ht) hsh⟩
        have ht' : (patched σ t ⊥ p k i r).pool.val b = some (finish, pp) :=
          (FMap.val_insert_of_ne _ hn.symm _).trans ht
        have hstep := EStep.mk (M := machine) (D := D) hfit (Step.ret ht') hd'
        simp only [Finset.union_empty, Finset.union_eq_left.2 hw] at hstep
        unfold patched
        rw [return_edit hn]
        exact hstep

end Proofs

end SSA.Refinement.Uniform
