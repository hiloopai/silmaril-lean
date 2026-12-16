module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Replay

/-!
# One projected allocation matches the other for each witness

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
    {σ : ConfigO} {c : Code Output} {t k : ℤ} {p g z : Share} {i : ℕ} {r : Rank}
    {a b : Unit ⊕ ℤ} {s s' u : St E}

noncomputable abbrev request (a : Unit ⊕ ℤ) := issue a (fun _ => finish)

theorem fitsEdit (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) (d : Code Output) :
    FitsAt sem (σ.setThr t d p) g z := by
  obtain ⟨_, he, hj⟩ := frameAt hf ht
  exact (fitsAt_base hf ht he hj hj.1 d).2

def canName (a : Unit ⊕ ℤ) (D : Finset ℤ) : Prop :=
  supp (𝔸 := ℤ) a ⊆ D

theorem issueNames {w : World} {v : Rank ⊕ ℤ} (ha : canName a D) (hv : allowed a v)
    (hw : Writes z.1 k i v w) (hs : supp (𝔸 := ℤ) z.1 ⊆ D) :
    D ∪ (supp z.1 ∪ supp (k, w)) ∪ supp z.1 = insert k D := by
  have ht := (suppTicket (i := i) (k := k) (a := a) hv).trans
    (Finset.insert_subset_insert k ha)
  rw [unionSupp hs, supp_prod, supp_name, w1 _ _ _ hw.2, advance_supp]
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have h : x ∈ supp (𝔸 := ℤ) (ticket k (i, v)) → x = k ∨ x ∈ D := fun hx => Finset.mem_insert.1 (ht hx)
  have h' : x ∈ supp (𝔸 := ℤ) z.1 → x ∈ D := fun hx => hs hx
  tauto

/-- Simulate a bounded run before and after its only machine action. -/
inductive Compare (E : Obs) [MulAction (FinPerm ℤ) E.Q] (r : Rank) : St E → St E → Prop
  | before {D σ q t i a b p : _} : 0 ∈ D → canName a D → canName b D → p.1 = writer i →
      Active σ t (request a) p → Known E D σ q →
      Compare E r (D, σ, q) (D, σ.setThr t (request b) p, q)
  | hidden {s u : _} : Hidden E r s u → Compare E r s u
  | same (s : _) : Compare E r s s

theorem Compare.move (h : Compare E r s u) {acc} (hm : (limited E r).move s acc s') :
    ∃ u', (sys machine sem E).move u acc u' ∧ Compare E r s' u' := by
  cases h with
  | same => exact ⟨_, hm.1, .same _⟩
  | hidden h =>
    obtain ⟨_, hm, hh⟩ := h.move hm
    exact ⟨_, hm, .hidden hh⟩
  | @before D σ q t i a b p h0 ha hb hp h hK =>
    have hK' := Known.reach w1 (Sys.Reach.move hm.1) hK
    have hD := reach_names (Sys.Reach.move hm.1)
    cases hm.1 with
    | mk hf he hM hf' hd =>
      have h' := h.ofPool hM.pool_eq
      obtain ⟨_, hf'⟩ := hf'
      exact ⟨_, .mk (fitsEdit hf h.here _) he (hM.setThr (FMap.mem_dom_of_eq_some h.here) _ _)
        ⟨_, fitsEdit hf' h'.here _⟩ hd, .before (hD h0) (ha.trans hD) (hb.trans hD) hp h' hK'⟩

theorem Compare.step (h : Compare E r s u) (hs : (limited E r).step s s') :
    ∃ u', (sys machine sem E).step u u' ∧ Compare E r s' u' := by
  cases h with
  | same => exact ⟨_, hs.1, .same _⟩
  | hidden h =>
    obtain ⟨_, hs, hh⟩ := h.step hs
    exact ⟨_, hs, .hidden hh⟩
  | @before D σ q t i a b p h0 ha hb hp h hK =>
    obtain ⟨hs, _, _⟩ := hs
    cases hs with
    | @mk _ _ τ _ _ B N z hf hs hd =>
      obtain ⟨k, v, w, rfl, rfl, hv, hw, rfl, hfit⟩ := issueInv h hp hf hs
      have hk : k ∉ D := Finset.disjoint_singleton_left.1 (Finset.disjoint_union_right.1 hd).1
      have hkey : k ∉ supp (𝔸 := ℤ) z.1 :=
        Finset.disjoint_singleton_left.1 (Finset.disjoint_union_right.1 hd).2
      have hz := hK.supp_whole hf
      rw [issueNames ha hv hw hz]
      have copy (v' : Rank) (w' : World) (hw' : Writes z.1 k i (.inl v') w') :
          (sys machine sem E).step (D, σ.setThr t (request b) p, q)
            (insert k D, σ.setThr t (park k finish) (issued k (i, .inl v'), p.2), q) := by
        have hf' := fitsEdit hf h.here (request b)
        have hs' := issueStep (h.set (request b) p) hp hf' (v := .inl v') trivial
          (fun h => hk (hb h)) hkey hw'
        have hh := EStep.mk (D := D) hf' hs' hd
        rw [Cfg.setThr_setThr, issueNames (v := .inl v') hb trivial hw' hz] at hh
        exact hh
      cases v with
      | inl v => exact ⟨_, copy v w hw, .same _⟩
      | inr l =>
        obtain ⟨w', hw'⟩ := can_write (v := .inl r) hw.1 hkey
        have hl : l ∈ D := by
          have hs : Supports (↑D : Set ℤ) l := fun π hπ =>
            Sum.inr.inj (permitFix (a := a) hv π ((supports_iff_supp.2 ha) π hπ))
          exact supp_subset hs (by simp [supp_name])
        have hh := Private.issue (c := park k finish) (i := i) hK h.here hl h0 hk
        refine ⟨_, copy r w' hw', .hidden ?_⟩
        have ht := Hidden.mk (r := r) hh (.inl ⟨rfl, h.set _ _⟩)
        unfold patched at ht
        rw [Cfg.setThr_setThr] at ht
        exact ht

theorem compareSim : Sys.Sim (limited E r) (sys machine sem E) (Compare E r) where
  step _ _ _ h hs := h.step hs
  move _ _ b _ h hm := by
    obtain ⟨_, hm, h'⟩ := h.move hm
    exact ⟨b, _, hm, id, h'⟩
  bot _ _ h hb := by
    cases h with
    | before _ _ _ _ h _ => exact keepBot h.here (fun e => (Tree.bot_ne_node _ _ e.symm).elim) _ hb
    | hidden h => cases h with | mk h _ => exact keepBot h.here id _ hb
    | same => exact hb

theorem Compare.observations (h : Compare E r s u) :
    u.2.2 = s.2.2 ∧ (s.2.1.pool.dom = ∅ → u.2.1 = s.2.1) := by
  cases h with
  | before _ _ _ _ h _ =>
    exact ⟨rfl, fun he => (Finset.notMem_empty _ (he ▸ FMap.mem_dom_of_eq_some h.here)).elim⟩
  | hidden h =>
    cases h with
    | mk h _ =>
      exact ⟨rfl, fun he => (Finset.notMem_empty _ (he ▸ FMap.mem_dom_of_eq_some h.here)).elim⟩
  | same => exact ⟨rfl, fun _ => rfl⟩

end Proofs

end SSA.Refinement.Uniform
