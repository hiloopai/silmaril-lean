module

public import Silmaril.SSA.FairPools.Spin.Defs
import Silmaril.Proofs.SSA.FairPools.Spin.Labels

/-! Ruling out a tail of stale CAS failures using two independent forms of fairness. -/

public section

namespace SSA.FairPools.Spin.Proofs
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c : State A X} {i : Thr A} {ℓ : A} {w : Word A}
  {p : Trace root X} {t : ℕ} {m : Mode}

theorem ready {c : State A X} (h : Waiting c i ℓ) (ho : OpenAt c ℓ) :
    ∃ B d, Takes root c i B d := by
  obtain ⟨κ, ht⟩ := h
  obtain ⟨w, hw, hf⟩ := ho
  exact ⟨∅, _, _, _, _, _, .acquire ht hw (probe_true_iff.mpr ⟨hf, rfl, rfl⟩),
    Finset.disjoint_empty_left _, rfl⟩

theorem same_lock {a : A} {r : ℕ} (ht : Waiting c i ℓ) (hm : Miss c i a r) : a = ℓ := by
  obtain ⟨_, ht⟩ := ht
  obtain ⟨_, _, _, hu, _⟩ := hm
  exact eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj (Option.some.inj (hu.symm.trans ht)))).2

theorem stable_win (hf : p.fair .weak) (hp : p.propagates)
    (ht : ∀ k, t ≤ k → Waiting (p.state k) i ℓ)
    (hw : ∀ k, t ≤ k → (p.state k).words.val ℓ = some w) (ho : w.state = .free) :
    ∃ k, t ≤ k ∧ p.wins i ℓ k := by
  obtain ⟨u, hu⟩ := hp i ℓ w.past.tick ⟨t, fun k hk => ⟨w, hw k hk, le_rfl⟩⟩
  obtain ⟨k, hk, he⟩ := hf i (max t u) fun k hk =>
    .inl (ready (ht k (by omega)) ⟨w, hw k (by omega), ho⟩)
  have htk : t ≤ k := by omega
  refine ⟨k, htk, ht k htk, he, ?_⟩
  cases h : p.miss k with
  | none => rfl
  | some pair =>
    obtain ⟨a,r⟩ := pair
    have hr := p.tick k
    rw [he, h] at hr
    obtain rfl := same_lock (ht k htk) hr.2.2
    exact (not_lt_of_ge (hu k r (by omega) he h) (stale hr.2.2 (hw k htk) ho)).elim

theorem tick_step (p : Trace root X) (k : ℕ) :
    RAModelBridge.Spin.Step root (p.state k) (p.names k) (p.state (k+1)) :=
  step.mpr ⟨p.pick k, p.miss k, p.tick k⟩

/-- Induct backwards from the endpoint to avoid assumptions on the name sets. -/
theorem prefix_run (p : Trace root X) (n k : ℕ) :
    ∃ B, RAModelBridge.Spin.Run root (p.state n) B (p.state (n+k)) := by
  induction k generalizing n with
  | zero => exact ⟨∅, .refl _⟩
  | succ k ih =>
    obtain ⟨B, hr⟩ := ih (n+1)
    rw [show n+k.succ = n+1+k by omega]
    exact ⟨_, .step (tick_step p n) hr⟩

theorem weak (hf : p.fair m) : p.fair .weak := by
  cases m
  · exact hf
  · exact Strong.weak hf

/-- Either advances recur, or the state freezes. On a frozen suffix
any id able to advance has to run. If it misses instead, it is a pending
acquire on a free word, and propagation forces a win. -/
theorem progress (hf : p.fair m) (hp : p.propagates) :
    Often (fun k => p.miss k = none) ∨
      ∃ t, BlockedSpin root (p.state t) ∧ ∀ k, t ≤ k → p.state k = p.state t := by
  by_cases h : Often (fun k => p.miss k = none)
  · exact .inl h
  right
  unfold Often at h
  push Not at h
  obtain ⟨t, hm⟩ := h
  have failed (k : ℕ) (hk : t ≤ k) :
      p.state (k+1) = p.state k ∧ ∃ ℓ r, Miss (p.state k) (p.pick k) ℓ r := by
    obtain ⟨⟨ℓ,r⟩, he⟩ := Option.ne_none_iff_exists'.mp (hm k hk)
    have hr := p.tick k
    rw [he] at hr
    exact ⟨hr.2.1, ℓ, r, hr.2.2⟩
  have eq (k : ℕ) (hk : t ≤ k) : p.state k = p.state t := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (failed k hk).1.trans ih
  refine ⟨t, ⟨retry.mpr ⟨p.pick t, (failed t le_rfl).2⟩, ?_⟩, eq⟩
  rintro ⟨B, d, ha⟩
  obtain ⟨i, hi⟩ := advance.mp ha
  obtain ⟨k, hk, he⟩ := weak hf i t fun k hk => by
    change Eligible root (p.state k) i
    rw [eq k hk]
    exact .inl ⟨B, d, hi⟩
  obtain ⟨ℓ, _, κ, w, _, ht, hw, _⟩ := (failed k hk).2
  rw [eq k hk, he] at ht
  rw [eq k hk] at hw
  obtain ⟨j, hj, _, _, hn⟩ := stable_win (t := t) (i := i) (ℓ := ℓ) (weak hf) hp
    (fun k hk => by rw [eq k hk]; exact ⟨κ, ht⟩)
    (fun k hk => by rw [eq k hk]; exact hw) (takes_free ht hw hi)
  exact hm j hj hn

theorem reflected (h : FairDiverges root m c) (hu : Unblocked root c) :
    RAModelBridge.Diverges root c.decode := by
  rcases h with ⟨B,d,i,hr,hb⟩ | ⟨p,rfl,hf,hp⟩
  · refine ⟨fun a => ∃ K, RAModelBridge.Run root a K d.decode, ⟨B, run_project hr⟩, ?_⟩
    rintro _ ⟨_, hr⟩
    cases hr with
    | refl => exact .inl ⟨i, hb⟩
    | step hs hr => exact .inr ⟨_, _, hs, _, hr⟩
  rcases progress hf hp with ha | ⟨t, ht, _⟩
  · apply progress_diverges (tick_step p)
    intro n
    obtain ⟨k, hk, he⟩ := ha n
    have ht := p.tick k
    rw [he] at ht
    exact ⟨k, hk, advance.mpr ⟨p.pick k, ht⟩⟩
  · obtain ⟨B, hr⟩ := prefix_run p 0 t
    rw [Nat.zero_add] at hr
    exact (hu B _ hr ht).elim

theorem unblocked {g : Heap A} {Q : Set (X × Heap A)}
    (ht : Total root c.decode g Q) : Unblocked root c := by
  rintro B d h ⟨⟨i,ℓ,κ,_,_,hi,_⟩, hn⟩
  obtain ⟨_,_,_,hex,hd⟩ := ht.completion _ _ (run_project h)
  cases hex with
  | refl => exact not_ended_acquire ℓ κ ((St.done_iff.mp hd).2 i _ hi)
  | step hs _ =>
    obtain ⟨e, ha, _⟩ := advance_realize hs
    exact hn ⟨_, e, ha⟩

end
end SSA.FairPools.Spin.Proofs
