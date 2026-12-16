module

public import Silmaril.SSA.LocalDivergence.Relay.Positive.Defs
public import Silmaril.SSA.LocalDivergence.Relay.ParentRun.Defs
import Silmaril.SSA.LocalDivergence.Relay.ParentRun.Thms
import Silmaril.SSA.LocalDivergence.Relay.Safety.Thms
import Silmaril.SSA.LocalDivergence.Relay.Start.Thms
import Silmaril.SSA.LocalDivergence.Relay.WorkerRun.Thms

/-!
# A growing chain of linked workers

In Neel Krishnaswami's pool calculus, a finite chain relays a certificate
from the newest worker to the parent. Delivery increments every expected
level, so extending the chain by one worker makes the next delivery possible.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.Positive
open Pool SepAlg
open scoped ProdAlg

variable {D : Finset ℤ} {σ σ' : Config Unit} {ts : List ℤ} {t r y x a ℓ : ℤ}
variable {n k : ℕ} {w : Worker} {m : Msg}

/-- The list is in delivery order. Each worker expects the certificate
issued by the preceding worker. The input is by `y` for `x` at level `n`
and the output is by `r` for `seed` at level `k`. -/
private inductive Chain (σ : Config Unit) (r : ℤ) (k : ℕ) : List ℤ → ℤ → ℤ → ℕ → Prop
  | nil : Chain σ r k [] r seed k
  | cons {ts : List ℤ} {t y a : ℤ} {w : Worker} {n : ℕ} :
      t ∉ ts → w.credit = .inr a → ActorAt σ t w (.check a y n) →
      Chain σ r k ts w.id a (n + 1) → Chain σ r k (t :: ts) y w.key n

private theorem Chain.fresh (h : Chain σ r k ts y x n) (ht : t ∉ σ.pool.dom) : t ∉ ts := by
  induction h with
  | nil => simp
  | cons _ _ ha _ ih =>
    obtain ⟨_, _, he, _⟩ := ha
    exact List.not_mem_cons_of_ne_of_not_mem (fun e => ht (e.symm ▸ FMap.mem_dom_of_eq_some he)) ih

private theorem Chain.keep (h : Chain σ r k ts y x n) (hk : Keeps t σ σ') (ht : t ∉ ts) :
    Chain σ' r k ts y x n := by
  induction h with
  | nil => exact .nil
  | cons hu hc ha _ ih =>
    obtain ⟨hne, htail⟩ := List.ne_and_not_mem_of_not_mem_cons ht
    exact .cons hu hc (hk.actor hne.symm ha) (ih htail)

/-- During one delivery each listening worker advances by one level.
The parent and all workers outside the chain stay in place. -/
private theorem deliver {i : ℕ} {c : Code Unit} (hs : Stable D σ)
    (hm : OnWire σ (.proof ℓ y x n)) (hp : ParentAt σ i c) (ht : seed ∉ ts)
    (h : Chain σ r k ts y x n) :
    ∃ D' σ' ℓ', (sys engine sem still).SReach (D, σ, ()) (D', σ', ()) ∧
      Stable D' σ' ∧ OnWire σ' (.proof ℓ' r seed k) ∧ ParentAt σ' i c ∧
      Chain σ' r (k + 1) ts y x (n + 1) ∧
      ∀ {v b u}, v ∉ ts → ActorAt σ v b u → ActorAt σ' v b u := by
  induction ts generalizing D σ ℓ y x n with
  | nil =>
    cases h
    exact ⟨_, _, _, .refl, hs, hm, hp, .nil, fun _ ha => ha⟩
  | cons t ts ih =>
    cases h with
    | @cons _ _ _ a w _ hf hc ha tail =>
      obtain ⟨hne, hrest⟩ := List.ne_and_not_mem_of_not_mem_cons ht
      have hr : respond w (.check a y n) (.proof ℓ y w.key n) =
          .make a (n + 1) (.check a y (n + 1)) := by simp [respond, issue, hc]
      obtain ⟨_, _, _, path, hs₁, keep, hm₁, ha₁⟩ := issue_turn hs hm ha hr
      obtain ⟨_, _, _, rest, hs₂, hm₂, hp₂, tail₂, outside⟩ :=
        ih hs₁ hm₁ (keep.parent hne hp) hrest (tail.keep keep hf)
      refine ⟨_, _, _, path.to_reflTransGen.trans rest, hs₂, hm₂, hp₂,
        .cons hf hc (outside hf ha₁) tail₂, ?_⟩
      intro v b u hv hactor
      obtain ⟨hvt, hvs⟩ := List.ne_and_not_mem_of_not_mem_cons hv
      exact outside hvs (keep.actor hvt hactor)

/-- At a loop boundary the newest worker awaits a successor. A proof
at level one from this worker will yield level `k + 1` at the parent.
The parent already knows the newest key to use for the next link. -/
private def Ready (k : ℕ) (D : Finset ℤ) (σ : Config Unit) : Prop :=
  Stable D σ ∧ ∃ m r t w a ts, OnWire σ m ∧ ParentAt σ (k + 1) (loopS (k + 1, r) w.key) ∧
    ActorAt σ t w (.awaitId a) ∧ w.credit = .inr a ∧ Chain σ r (k + 1) ts w.id a 1 ∧
    seed ∉ t :: ts ∧ t ∉ ts

private theorem complete (hs : Stable D σ) (hm : OnWire σ (.proof ℓ w.id a 0))
    (hp : ParentAt σ (k + 1) (parent loopS (.take (k, r) w.key)))
    (ha : ActorAt σ t w (.awaitId a)) (hc : w.credit = .inr a)
    (h : Chain σ r k ts w.id a 0) (hsep : seed ∉ t :: ts) (ht : t ∉ ts) :
    ∃ D' σ', Path D σ D' σ' ∧ Ready k D' σ' := by
  obtain ⟨hne, hrest⟩ := List.ne_and_not_mem_of_not_mem_cons hsep
  obtain ⟨_, _, _, path, hs₁, hm₁, hp₁, h₁, outside⟩ := deliver hs hm hp hrest h
  obtain ⟨_, _, finish, hs₂, keep, hm₂, hp₂⟩ :=
    finish_turn (a := (k, r)) hs₁ hm₁ hp₁ (by simp [accepts])
  exact ⟨_, _, Relation.TransGen.trans_right path finish, hs₂, _, r, t, w, a, ts,
    hm₂, hp₂, keep.actor hne.symm (outside ht ha), hc, h₁.keep keep hrest, hsep, ht⟩

private theorem fresh_parent {i : ℕ} {c : Code Unit} (hp : ParentAt σ i c) (ht : t ∉ σ.pool.dom) :
    seed ≠ t := by
  obtain ⟨_, he, _⟩ := hp
  exact fun e => ht (e ▸ FMap.mem_dom_of_eq_some he)

private theorem first (hs : Stable D σ) (hm : OnWire σ m)
    (hp : ParentAt σ 0 (loopS (0, seed) seed)) :
    ∃ D' σ', Path D σ D' σ' ∧ Ready 0 D' σ' := by
  obtain ⟨_, _, t, w, fork, hs₁, _, hm₁, hp₁, ha₁, hc, ht⟩ :=
    fork_turn (a := (0, seed)) hs hm hp
  have hne := fresh_parent hp ht
  have hr : respond w (.start true) m = .make seed 0 (.awaitId seed) := by
    simp [respond, issue, hc]
  obtain ⟨_, _, _, zero, hs₂, keep, hm₂, ha₂⟩ := issue_turn hs₁ hm₁ ha₁ hr
  obtain ⟨_, _, done, hready⟩ :=
    complete (k := 0) (r := w.id) hs₂ hm₂ (keep.parent hne hp₁) ha₂ hc .nil
      (by simp [hne]) (by simp)
  exact ⟨_, _, (fork.trans zero).trans done, hready⟩

private theorem next (hready : Ready k D σ) : ∃ D' σ', Path D σ D' σ' ∧ Ready (k + 1) D' σ' := by
  obtain ⟨hs, m, r, t, w, a, ts, hm, hp, ha, hc, chain, hsep, ht⟩ := hready
  obtain ⟨hst, hsrest⟩ := List.ne_and_not_mem_of_not_mem_cons hsep
  obtain ⟨_, _, v, b, fork, hs₁, keep₁, hm₁, hp₁, hb₁, hlink, hfresh⟩ :=
    fork_turn (a := (k + 1, r)) hs hm hp
  have hsv := fresh_parent hp hfresh
  have htv : t ≠ v := by
    obtain ⟨_, _, he, _⟩ := ha
    exact fun e => hfresh (e ▸ FMap.mem_dom_of_eq_some he)
  have hv := chain.fresh hfresh
  have hvall := List.not_mem_cons_of_ne_of_not_mem htv.symm hv
  -- The successor announces its credential before the predecessor discloses its key.
  have hello : respond b (.start false) m = .write (.hello b.id) .awaitKey := rfl
  obtain ⟨_, _, send, hs₂, keep₂, hm₂, hb₂⟩ := send_turn hs₁ hm₁ hb₁ hello
  have ha₂ := keep₂.actor htv (keep₁.actor hst.symm ha)
  have key : respond w (.awaitId a) (.hello b.id) = .write (.key w.key) (.check a b.id 0) := rfl
  obtain ⟨_, σ₃, tell, hs₃, keep₃, hm₃, ha₃⟩ := send_turn hs₂ hm₂ ha₂ key
  have chain₃ : Chain σ₃ r (k + 1) (t :: ts) b.id w.key 0 :=
    .cons ht hc ha₃ (((chain.keep keep₁ hsrest).keep keep₂ hv).keep keep₃ ht)
  have hp₃ := keep₃.parent hst (keep₂.parent hsv hp₁)
  -- The new worker can issue level zero for exactly the key just disclosed.
  have hr : respond b .awaitKey (.key w.key) = .make w.key 0 (.awaitId w.key) := by
    simp [respond, issue, hlink]
  obtain ⟨_, _, _, zero, hs₄, keep₄, hm₄, hb₄⟩ :=
    issue_turn hs₃ hm₃ (keep₃.actor htv.symm hb₂) hr
  obtain ⟨_, _, done, hnext⟩ := complete (k := k + 1) (r := r) hs₄ hm₄
    (keep₄.parent hsv hp₃) hb₄ hlink (chain₃.keep keep₄ hvall)
    (List.not_mem_cons_of_ne_of_not_mem hsv hsep) hvall
  exact ⟨_, _, (((fork.trans send).trans tell).trans zero).trans done, hnext⟩

private theorem Chain.count (h : Chain σ r k ts y x n) :
    ts.toFinset.card + n = k ∧ ts.toFinset ⊆ σ.pool.dom := by
  induction h with
  | nil => simp
  | cons hne _ ha _ ih =>
    obtain ⟨_, _, ht, _⟩ := ha
    rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using hne)]
    exact ⟨by omega, Finset.insert_subset (FMap.mem_dom_of_eq_some ht) ih.2⟩

private theorem size (h : Ready k D σ) :
    k + 2 ≤ σ.pool.dom.card ∧ ∃ m r x, OnWire σ m ∧ ParentAt σ (k + 1) (loopS (k + 1, r) x) := by
  obtain ⟨_, m, r, t, w, a, ts, hm, hp, ⟨_, _, ht, _⟩, _, hc, hs, hu⟩ := h
  refine ⟨?_, m, r, w.key, hm, hp⟩
  obtain ⟨_, he, _⟩ := hp
  obtain ⟨hlen, hdom⟩ := hc.count
  have hsub : insert seed (insert t ts.toFinset) ⊆ σ.pool.dom :=
    Finset.insert_subset (FMap.mem_dom_of_eq_some he)
      (Finset.insert_subset (FMap.mem_dom_of_eq_some ht) hdom)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hs),
    Finset.card_insert_of_notMem (by simpa using hu)] at hcard
  omega

private abbrev Boundary (k : ℕ) := {s : Finset ℤ × Config Unit // Ready k s.1 s.2}

private theorem extend (k : ℕ) (s : Boundary k) :
    ∃ s' : Boundary (k + 1), Path s.val.1 s.val.2 s'.val.1 s'.val.2 := by
  obtain ⟨D', σ', h, hv⟩ := next s.property
  exact ⟨⟨(D', σ'), hv⟩, h⟩

theorem source_growth :
    ∃ f : ℕ → Finset ℤ × Config Unit, f 0 = (params, start (Tree.dagger source initial)) ∧
      ∀ k, Path (f k).1 (f k).2 (f (k + 1)).1 (f (k + 1)).2 ∧
        k + 2 ≤ (f (k + 1)).2.pool.dom.card ∧ ∃ m r x, OnWire (f (k + 1)).2 m ∧
          ParentAt (f (k + 1)).2 (k + 1) (loopS (k + 1, r) x) := by
  let σ := start (Tree.dagger source initial)
  have hs : Stable params σ := ⟨goodS, knownS⟩
  have hm : OnWire σ .idle := FMap.val_insert_self _ _ _
  have hp : ParentAt σ 0 (loopS (0, seed) seed) :=
    ⟨_, FMap.val_single_self _ _, Sub.of_join_left (join_emp _)⟩
  obtain ⟨D, τ, hstart, hv⟩ := first hs hm hp
  let seq : (k : ℕ) → Boundary k :=
    Nat.rec ⟨(D, τ), hv⟩ (fun k s => Classical.choose (extend k s))
  let f : ℕ → Finset ℤ × Config Unit
    | 0 => (params, σ)
    | k + 1 => (seq k).val
  refine ⟨f, rfl, fun k => ⟨?_, size (seq k).property⟩⟩
  cases k with
  | zero => exact hstart
  | succ k => exact Classical.choose_spec (extend k (seq k))

theorem source_div : (sys engine sem still).Div (params, start (Tree.dagger source initial), ()) := by
  obtain ⟨f, he, step⟩ := source_growth
  let s (k : ℕ) := ((f k).1, (f k).2, ())
  have path (k : ℕ) : Relation.TransGen (sys engine sem still).step (s k) (s (k + 1)) := (step k).1
  let I u := ∃ k, Relation.TransGen (sys engine sem still).step u (s k)
  refine ⟨I, ⟨1, ?_⟩, ?_⟩
  · have h := (step 0).1
    rw [he] at h
    exact h
  · rintro u ⟨k, h⟩
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact Or.inr ⟨_, h, k + 1, path k⟩
    | head h rest _ => exact Or.inr ⟨_, h, k, rest⟩

end SSA.LocalDivergence.Relay.Proofs.Positive
