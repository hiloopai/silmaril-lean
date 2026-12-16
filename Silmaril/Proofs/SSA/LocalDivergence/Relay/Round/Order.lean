module

public import Silmaril.SSA.LocalDivergence.Relay.Safety.Defs
public import Silmaril.SSA.PoolTraces.Comparison.Finite.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Round.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Round.Track
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Round.Replay
import Silmaril.SSA.LocalDivergence.Relay.Reverse.Thms
import Silmaril.SSA.LocalDivergence.Relay.Snapshot.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms

/-!
# The full order for one round

First lift every source run to a run with an annotation. Then choose
one capacity for the observed run, not a new capacity at each transition.
The operations and observations are due to Neel Krishnaswami.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

namespace SSA.LocalDivergence.Relay.Proofs.Round

open Nom Pool
variable (E : Observer) [MulAction (FinPerm ℤ) E.Q] (t : ℤ) (e : Entry)

private structure Valid (m : Mark) (s : At E) : Prop where
  seats : Seats t e s.2.1 m
  watching : Watching E e s.1 s.2.1 s.2.2 m
  known : Known E s.1 s.2.1 s.2.2
  good : Good engine sem s.1 s.2.1 (E.part s.2.2)

private inductive Tick : Mark × At E → Mark × At E → Prop where
  | mk {D σ q m u B N σ' m' z}
      (hf : FitsAt sem σ (E.part q) z) (hs : Step engine sem σ (E.part q) u B N σ')
      (hb : Disjoint B D) (he : MarkEdge t e m σ u B N m' σ')
      (hv : Valid E t e m' (D ∪ N, σ', q)) : Tick (m, D, σ, q) (m', D ∪ N, σ', q)

private def traceSys : Sys (Mark × At E) where
  step := Tick E t e
  move s b s' := (sys engine sem E).move s.2 b s'.2 ∧ s'.1 = s.1 ∧ Valid E t e s'.1 s'.2
  bot s := s.2.2.1.AtBot

private def records (s : At E) (r : Mark × At E) : Prop :=
  r.2 = s ∧ Valid E t e r.1 s

private theorem record : (sys engine sem E).Sim (traceSys E t e) (records E t e) := by
  constructor
  · rintro _ ⟨m, D, σ, q⟩ s' ⟨rfl, hv⟩ hs
    have hK := Known.step w1 hv.known hs
    have hG := EStep.good hs hv.good
    cases hs with
    | @mk _ _ σ' _ _ _ N _ hf hs hd =>
      have hb := Disjoint.mono_right Finset.subset_union_left hd
      obtain ⟨m', he, ha, hw⟩ := track_step hv.seats hv.watching hv.known hv.good hf hs hb
      rw [known_union hv.known hf] at hK hG ⊢
      have hv' : Valid E t e m' (D ∪ N, σ', q) := ⟨ha, hw, hK, hG⟩
      exact ⟨_, .mk hf hs hb he hv', rfl, hv'⟩
  · rintro _ ⟨m, D, σ, q⟩ b ⟨D', σ', q'⟩ ⟨rfl, hv⟩ hm
    obtain ⟨ha, hw⟩ := track_move hv.seats hv.watching hv.known hm
    have hv' : Valid E t e m (D', σ', q') :=
      ⟨ha, hw, Known.move hv.known hm, EMove.good hm hv.good⟩
    exact ⟨b, (m, D', σ', q'), ⟨hm, rfl, hv'⟩, id, rfl, hv'⟩
  · rintro _ _ ⟨rfl, _⟩ hb
    exact hb

private inductive Follows (n : ℕ) : Mark × At E → At E → Prop where
  | mk {m D σ τ q} (hv : Valid E t e m (D, σ, q)) (hk : Known E D τ q)
      (hg : Good engine sem D τ (E.part q)) (hm : Matched t e n σ τ m) :
      Follows n (m, D, σ, q) (D, τ, q)

private theorem observer_eq {n : ℕ} {r : Mark × At E} {s : At E}
    (h : Follows E t e n r s) : s.2.2 = r.2.2.2 := by cases h; rfl

private theorem estep {D B N : Finset ℤ} {τ τ' : Config Result} {q : E.Q} {u : ℤ}
    (hk : Known E D τ q) (hg : Good engine sem D τ (E.part q)) (hb : Disjoint B D)
    (hs : Step engine sem τ (E.part q) u B N τ') :
    (sys engine sem E).step (D, τ, q) (D ∪ N, τ', q) := by
  obtain ⟨_, hf⟩ := hg.fits
  rw [← known_union hk hf]
  exact .mk hf hs (by rwa [Finset.union_eq_left.mpr (hk.supp_whole hf)])

private theorem snapshot :
    Snapshot (traceSys E t e) (sys engine sem E) (fun r => r.1.budget) (Follows E t e) := by
  constructor
  · rintro r r' n (hs | ⟨b, _, hm, _⟩) h
    · cases hs with | mk _ _ _ he _ => exact stable he h
    · rwa [hm]
  · rintro n _ _ _ hn h₁ h₂ ⟨hv, hk, hg, hm⟩ ⟨hf, hs, hb, he, hv'⟩
    obtain ⟨_, _, hN, hs', hm'⟩ := replay_step he hs hf hv.known hb hv.seats hv.watching
      hv'.watching hn h₁ h₂ hm
    have h := estep E hk hg hb hs'
    rw [hN] at h
    exact ⟨_, h, .mk hv' (Known.step w1 hk h) (EStep.good h hg) hm'⟩
  · rintro n _ _ b ⟨m', D', σ', q'⟩ _ _ _ ⟨hv, hk, hg, hr⟩ ⟨hm, rfl, hv'⟩
    obtain ⟨_, hm', hr'⟩ := replay_move hm hv.known hk hg hv.seats hr
    exact ⟨_, hm', .mk hv' (Known.move hk hm') (EMove.good hm' hg) hr'⟩
  · rintro n _ _ _ _ ⟨hv, _, _, _⟩ hb
    exact (not_bot hv.seats hb).elim

private theorem compare {D : Finset ℤ} {σ τ : Config Result} {q : E.Q}
    (hv : Valid E t e .ready (D, σ, q))
    (hk : Known E D τ q) (hg : Good engine sem D τ (E.part q))
    (hm : ∀ n, Matched t e n σ τ .ready) : PoolLe engine sem E D σ τ q := by
  have h₀ : records E t e (D, σ, q) (.ready, D, σ, q) := ⟨rfl, hv⟩
  have h₁ : ∀ n, 1 ≤ n → Follows E t e n (.ready, D, σ, q) (D, τ, q) :=
    fun n _ => .mk hv hk hg (hm n)
  have hl := record E t e
  have hr := snapshot E t e
  constructor
  · rintro σ' q' ⟨he, D', h⟩
    obtain ⟨_, _, _, hv'⟩ := hl.reach h₀ h
    exact (live hv'.seats he).elim
  · rintro q' ⟨D', σ', h⟩
    obtain ⟨r, h', he, _⟩ := hl.reach h₀ h
    obtain ⟨_, _, ⟨K, τ', a⟩, h'', hf⟩ := hr.reach h₁ h'
    have : a = q' := (observer_eq E t e hf).trans (congrArg (fun s : At E => s.2.2) he)
    subst a
    exact ⟨K, τ', h''⟩
  · rintro q' ⟨D', σ', h, hd⟩
    obtain ⟨r, h', he⟩ := hl.reach h₀ h
    obtain ⟨_, _, ⟨K, τ', a⟩, h'', hf, hd'⟩ := hr.reach_div h₁ h' (hl.div he hd)
    have : a = q' := (observer_eq E t e hf).trans (congrArg (fun s : At E => s.2.2) he.1)
    subst a
    exact ⟨K, τ', h'', hd'⟩
  · exact fun h => hr.inf h₁ (hl.inf h₀ h)

variable {e}

public theorem forward_round {D : Finset ℤ} {p : PartR}
    (hs : params ⊆ D) (he : Supports (↑D : Set ℤ) (Tree.ret e : Code Entry)) (hp : (e, p) ∈ J D) :
    Le engine sem D (Tree.bind (source e) (Tree.rmap project)) (target (project e)) p := by
  have h := reverse_round hs he hp
  rw [source_project] at h ⊢
  refine ⟨h.safe', h.safe, showsLe_iff.mpr ?_⟩
  intro E _ K q t T o hD hK hF
  have ha : SafeRet engine sem K _ p := h.safe'.weaken hD (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  have hb : SafeRet engine sem K _ p := h.safe.weaken hD (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  have hf := (prel_one T t _ (target (project e)) p (tokOne t o) FMap.empty SepAlg.emp).fits_iff.mpr hF
  refine compare E t e ⟨?_, ?_, hK.known ha.supports, ha.good_one hF⟩
    (hK.known hb.supports) (hb.good_one hf) ?_
  · exact ⟨p, FMap.val_single_self .., fun s hst => FMap.val_single_of_ne hst _⟩
  · exact ⟨hs.trans hD, (supp_subset (Tree.supports_ret_iff.mp he)).trans hD⟩
  · intro n
    refine ⟨p, FMap.val_single_self .., ?_⟩
    simp only [Cfg.one, Cfg.setThr, fmap_single_insert, target, project]

end SSA.LocalDivergence.Relay.Proofs.Round
