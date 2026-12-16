module

public import Silmaril.SSA.LocalDivergence.Relay.Safety.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Machine.Defs
public import Silmaril.SSA.PoolTraces.Comparison.Finite.Defs
import Silmaril.SSA.LocalDivergence.Relay.Safety.Thms
import Silmaril.SSA.LocalDivergence.Relay.Turns.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms
import Silmaril.SSA.PoolTraces.Comparison.Finite.Thms

/-!
# Matching the target's choice in Neel Krishnaswami's pool calculus

The choice can be delayed by arbitrarily many environment moves. While
it is pending the two pools differ only in the continuation of their
sole thread. On choosing, they enter exactly the same configuration.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

namespace SSA.LocalDivergence.Relay.Proofs.Reverse
open Nom Pool

variable {X : Type} {f g : ℤ × ℕ → Code X}

private inductive Pending (E : Env ℤ World Formula X) (f g : ℤ × ℕ → Code X) :
    Finset ℤ × Config X × E.Q → Finset ℤ × Config X × E.Q → Prop where
  | mk {D T t p tk out rest q} :
      Pending E f g (D, ⟨T, FMap.single t (chooseKey f, p), tk, out, rest⟩, q)
        (D, ⟨T, FMap.single t (chooseKey g, p), tk, out, rest⟩, q)

private theorem until_pick (E : Env ℤ World Formula X)
    (h : ∀ x n, ∃ m, g (x, m) = f (x, n)) :
    (sys engine sem E).Until (sys engine sem E) (Pending E f g) Eq := by
  constructor
  · rintro _ _ _ @⟨D, T, t, p, tk, out, rest, q⟩ hs
    cases hs with
    | mk hF hs hd =>
      cases one_thr_eq hs.mem_pool
      have hF' := (prel_one T t (chooseKey f) (chooseKey g) p tk out rest).fitsAt hF
      obtain ⟨x, n, rfl, hx, rfl, rfl⟩ := chooseKey_at_inv hF hs (FMap.val_single_self ..)
      obtain ⟨m, hm⟩ := h x n
      have hs' := step_chooseKey_at hF' (FMap.val_single_self ..) hx m
      refine ⟨_, .mk hF' hs' hd, Or.inr ?_⟩
      simp only [Cfg.setThr, fmap_single_insert, hm]
  · rintro _ _ b _ @⟨D, T, t, p, tk, out, rest, q⟩ hm
    cases hm with
    | mk hF he hm hfit hd =>
      obtain ⟨T', tk', out', rfl, _, hm'⟩ := hm.one (chooseKey g)
      have hF' := (prel_one T t (chooseKey f) (chooseKey g) p tk out rest).fitsAt hF
      have hfit' := (prel_one T' t (chooseKey f) (chooseKey g) p tk' out' rest).fits_iff.mpr hfit
      exact ⟨b, _, .mk hF' he hm' hfit' hd, id, Or.inl .mk⟩
  · rintro _ _ ⟨⟩ hb
    exact (one_not_atBot hb).elim

private theorem pick_shows [Nominal ℤ X] {D : Finset ℤ} {p : PartR}
    (h : ∀ x n, ∃ m, g (x, m) = f (x, n)) :
    ShowsLe engine sem D (chooseKey f) (chooseKey g) p := by
  apply showsLe_iff.mpr
  intro E _ A q t T o _ _ _
  have h0 : Pending E f g (A, Cfg.one T t (chooseKey f) p o, q)
      (A, Cfg.one T t (chooseKey g) p o, q) := .mk
  obtain ⟨he, hc, hd, hi⟩ := PoolLe.of_until (until_pick E h)
    (by rintro _ _ ⟨⟩; exact ⟨rfl, by simp⟩)
    (by rintro u _ rfl; exact ⟨rfl, rfl, PoolLe.refl ..⟩) h0
  exact ⟨he, hc, hd, hi⟩

public theorem reverse_round {D : Finset ℤ} {e : Entry} {p : PartR}
    (hs : params ⊆ D) (he : Supports (↑D : Set ℤ) (Tree.ret e : Code Entry)) (hp : (e, p) ∈ J D) :
    Le engine sem D (target (project e)) (Tree.bind (source e) (Tree.rmap project)) p := by
  have ht := unif.hc' D (project e) p hs (supports_ret_image unif.hτs hs he) (unif.hτJ D e p hp)
  have hr := unif.safe_rmap hs (unif.hc D e p hs he hp)
  refine ⟨ht.weaken le_rfl (fun _ _ _ => Set.subset_univ _) (fun _ _ _ => le_rfl),
    hr.weaken le_rfl (fun _ _ _ => Set.subset_univ _) (fun _ _ _ => le_rfl), ?_⟩
  rw [source_project, target, parent_pick, parent_pick]
  exact pick_shows fun _ n => ⟨n + 1, rfl⟩

end SSA.LocalDivergence.Relay.Proofs.Reverse
