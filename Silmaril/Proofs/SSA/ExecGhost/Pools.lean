module

public import Silmaril.SSA.ExecGhost.Pools.Defs

/-! # Observation steps and lock-preserving erasure in Krishnaswami's pool -/

public section

namespace SSA.ExecGhost.Proofs

open Nom Machine

variable {𝔸 W X : Type} {S : ActSig} [DecidableEq 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {p : S.Kind → Kind} {R : Thread 𝔸 S X → Thread 𝔸 S X → Prop}
  {σ σ' τ τ' : St 𝔸 S X} {i : Thr 𝔸} {t u : Thread 𝔸 S X}
private theorem rev (L : Link R σ τ) : Link (fun a b => R b a) τ σ :=
  ⟨L.locks.symm, fun a => (L.modes a).symm, L.ids.symm, fun h k => L.atId k h⟩

private theorem findRow (L : Link R σ τ) (h : σ.tree i = some t) :
    ∃ u, τ.tree i = some u ∧ R t u := by
  obtain ⟨u, e⟩ := St.mem_threads.mp (L.ids ▸ St.mem_threads.mpr ⟨t, h⟩)
  exact ⟨u, e, L.atId h e⟩

private theorem changeRows (L : Link R σ τ) (hi : i ∈ σ.threads)
    (h : R t u) (ht : HasSupp t) (hu : HasSupp u) :
    Link R (σ.setTree i t) (τ.setTree i u) := by
  refine ⟨by rw [St.lk_setTree, St.lk_setTree, L.locks],
    fun a => by rw [St.mode_setTree, St.mode_setTree, L.modes],
    by rw [St.threads_setTree, St.threads_setTree, L.ids], ?_⟩
  intro j c d hc hd
  by_cases e : j = i
  · subst j
    rw [St.tree_setTree_self hi ht] at hc
    rw [St.tree_setTree_self (L.ids ▸ hi) hu] at hd
    exact (Option.some.inj hc) ▸ (Option.some.inj hd) ▸ h
  · rw [St.tree_setTree_of_ne e] at hc hd
    exact L.atId hc hd

private theorem addRows (L : Link R σ τ) (a : 𝔸) (h : R t u) (ht : HasSupp t) (hu : HasSupp u) :
    Link R (σ.addThr a t) (τ.addThr a u) := by
  refine ⟨L.locks, ?_, by rw [St.threads_addThr, St.threads_addThr, L.ids], ?_⟩
  · intro b
    by_cases e : b = a
    · subst b
      rw [St.mode_addThr_self, St.mode_addThr_self]
    · rw [St.mode_addThr_of_ne e, St.mode_addThr_of_ne e, L.modes]
  · intro j c d hc hd
    by_cases e : j = Sum.inl a
    · subst j
      rw [St.tree_addThr_self _ _ ht] at hc
      rw [St.tree_addThr_self _ _ hu] at hd
      exact (Option.some.inj hc) ▸ (Option.some.inj hd) ▸ h
    · rw [St.tree_addThr_of_ne e] at hc hd
      exact L.atId hc hd

private theorem dropRows (L : Link R σ τ) (a : 𝔸) : Link R (σ.dropThr a) (τ.dropThr a) := by
  refine ⟨L.locks, ?_, by rw [St.threads_dropThr, St.threads_dropThr, L.ids], ?_⟩
  · intro b
    by_cases e : b = a
    · subst b
      rw [St.mode_dropThr_self, St.mode_dropThr_self]
    · rw [St.mode_dropThr_of_ne e, St.mode_dropThr_of_ne e, L.modes]
  · intro j c d hc hd
    by_cases e : j = Sum.inl a
    · subst j
      rw [St.tree_dropThr_self] at hc
      cases hc
    · rw [St.tree_dropThr_of_ne e] at hc hd
      exact L.atId hc hd

private theorem detachRows (L : Link R σ τ) (a : 𝔸) (ha : a ∈ σ.thr.dom) :
    Link R (σ.detach a) (τ.detach a) := by
  have hb := St.inl_mem_threads.mp (L.ids ▸ St.inl_mem_threads.mpr ha)
  refine ⟨by rw [St.lk_detach, St.lk_detach, L.locks], ?_,
    by rw [St.threads_detach, St.threads_detach, L.ids], ?_⟩
  · intro b
    by_cases e : b = a
    · subst b
      rw [St.mode_detach_self ha, St.mode_detach_self hb]
    · rw [St.mode_detach_of_ne e, St.mode_detach_of_ne e, L.modes]
  · intro j c d hc hd
    rw [St.tree_detach] at hc hd
    exact L.atId hc hd

private theorem lockRows (L : Link R σ τ) (a : 𝔸) (s : LockSt) :
    Link R (σ.setLock a s) (τ.setLock a s) :=
  ⟨congrArg (fun m => m.insert a s) L.locks, L.modes, L.ids, L.atId⟩

private theorem unlockRows (L : Link R σ τ) (a : 𝔸) : Link R (σ.dropLock a) (τ.dropLock a) :=
  ⟨congrArg (fun m => m.erase a) L.locks, L.modes, L.ids, L.atId⟩

/-- A pending observation has no matching head until it runs. -/
private def Pending (p : S.Kind → Kind) (t : Thread 𝔸 S X) : Prop :=
  ∃ (k : S.Kind) (v : S.Arg k) (f : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Thread 𝔸 S X),
    t = Tree.node ⟨.inl k, v⟩ f ∧ p k = .observe

private def Faces (p : S.Kind → Kind) (R : Thread 𝔸 S X → Thread 𝔸 S X → Prop)
    (σ τ : St 𝔸 S X) : Prop :=
  Link (fun c d => Head p R c d ∨ Pending p c) σ τ

private theorem faces (L : Link (Erases p) σ τ) : Faces p (Erases p) σ τ := by
  refine ⟨L.locks, L.modes, L.ids, fun h k => ?_⟩
  rcases erases_cases (L.atId h k) with hh | ⟨k, v, f, he, ho, _⟩
  · exact .inl hh
  · exact .inr ⟨k, v, f, he, ho⟩

private theorem flatFaces (L : Link (Head p R) σ τ) : Faces p R σ τ :=
  ⟨L.locks, L.modes, L.ids, fun h k => .inl (L.atId h k)⟩

private theorem reverseHeads (L : Link (Head p R) σ τ) :
    Link (Head p (fun c d => R d c)) τ σ :=
  ⟨L.locks.symm, fun a => (L.modes a).symm, L.ids.symm, fun h k => head_flip (L.atId k h)⟩

private theorem matching {a : (thrSig 𝔸 S).Act} {f : (thrSig 𝔸 S).R a → Thread 𝔸 S X}
    (L : Faces p R σ τ) (ht : σ.tree i = some (Tree.node a f))
    (ha : classify p a.kind ≠ .observe) :
    ∃ g, τ.tree i = some (Tree.node a g) ∧ ∀ b, R (f b) (g b) := by
  obtain ⟨u, hu, hh | ⟨k, v, _, he, hp⟩⟩ := findRow L ht
  · obtain ⟨_, g, rfl, hf⟩ := head_node hh
    exact ⟨g, hu, hf⟩
  · cases Tree.node_act_inj he
    exact (ha hp).elim

private theorem endRow (L : Faces p R σ τ) (ht : σ.tree i = some t) (hu : τ.tree i = some u)
    (he : Ended t) : Ended u := by
  rcases L.atId ht hu with hh | ⟨k, v, f, rfl, _⟩
  · exact head_ended hh he
  · exact (not_ended_base k v f he).elim

private theorem done (L : Faces p R σ τ) {x : X} (h : σ.Done x) : τ.Done x := by
  obtain ⟨hm, he⟩ := St.done_iff.mp h
  obtain ⟨u, hu, hh | ⟨k, v, f, eq, _⟩⟩ := findRow L hm
  · refine St.done_iff.mpr ⟨hu.trans (congrArg some (head_ret hh)), fun i d hd => ?_⟩
    obtain ⟨c, hc, _⟩ := findRow (rev L) hd
    exact endRow L hc hd (he i c hc)
  · exact (Tree.ret_ne_node _ _ _ eq).elim

private theorem bottom (L : Faces p R σ τ) (h : σ.tree i = some ⊥) : τ.tree i = some ⊥ := by
  obtain ⟨u, hu, hh | ⟨k, v, f, eq, _⟩⟩ := findRow L h
  · exact hu.trans (congrArg some (head_bot hh))
  · exact (Tree.bot_ne_node _ _ eq).elim

private theorem joinable (L : Link R σ τ) (a : 𝔸) : σ.Joinable a ↔ τ.Joinable a := by
  rw [St.joinable_iff, St.joinable_iff, L.modes]

private theorem joinReady (L : Faces p R σ τ) {a : 𝔸} (h : σ.JoinReady a) : τ.JoinReady a := by
  obtain ⟨hm, c, hc, he⟩ := St.joinReady_iff.mp h
  obtain ⟨d, hd, _⟩ := findRow L hc
  exact St.joinReady_iff.mpr ⟨(L.modes a).symm.trans hm, d, hd, endRow L hc hd he⟩

theorem done_of_erases (L : Link (Erases p) σ τ) (x : X) : σ.Done x → τ.Done x := by
  exact done (faces L)

theorem bottom_of_erases (L : Link (Erases p) σ τ) (h : σ.tree i = some ⊥) :
    τ.tree i = some ⊥ := by
  exact bottom (faces L) h

theorem done_of_aligned (L : Link (Head p R) σ τ) (x : X) : τ.Done x → σ.Done x := by
  exact done (flatFaces (reverseHeads L))

theorem bottom_of_aligned (L : Link (Head p R) σ τ) (h : τ.tree i = some ⊥) :
    σ.tree i = some ⊥ := by
  exact bottom (flatFaces (reverseHeads L)) h

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
  {w w' : W} {B : Finset 𝔸}

private theorem subSupp {a : (thrSig 𝔸 S).Act} {f : (thrSig 𝔸 S).R a → Thread 𝔸 S X}
    (ht : σ.tree i = some (Tree.node a f)) (b : (thrSig 𝔸 S).R a) : HasSupp (f b) :=
  ⟨_, Tree.supports_node_sub (St.supports_tree (supp_supports σ) ht) b⟩

private theorem afterNode {a : (thrSig 𝔸 S).Act} {f g : (thrSig 𝔸 S).R a → Thread 𝔸 S X}
    (L : Link R σ τ) (ht : σ.tree i = some (Tree.node a f))
    (hu : τ.tree i = some (Tree.node a g)) (h : ∀ b, R (f b) (g b)) (b : (thrSig 𝔸 S).R a) :
    Link R (σ.setTree i (f b)) (τ.setTree i (g b)) :=
  changeRows L (St.mem_threads.mpr ⟨_, ht⟩) (h b) (subSupp ht b) (subSupp hu b)

private theorem copyStep (L : Link R σ τ) (F : Faces p R σ τ)
    (hs : M.PoolStep σ w B σ' w') (hd : Disjoint B (supp τ)) :
    (∃ τ', M.PoolStep τ w B τ' w' ∧ Link R σ' τ') ∨
    ∃ (i : Thr 𝔸) (k : S.Kind) (v : S.Arg k)
      (f : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Thread 𝔸 S X) (b : S.Ret k),
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ f) ∧ p k = .observe ∧
      M.ActStep ⟨k, v⟩ w B b w' ∧ σ' = σ.setTree i (f b) := by
  cases hs with
  | @base i k v f _ _ _ b ht ha _ =>
    by_cases h : p k = .observe
    · exact .inr ⟨i, k, v, f, b, ht, h, ha, rfl⟩
    · obtain ⟨g, hu, hg⟩ := matching F ht h
      exact .inl ⟨_, .base hu ha hd, afterNode L ht hu hg b⟩
  | @fork i f _ a ht _ hw =>
    obtain ⟨g, hu, hg⟩ := matching F ht Kind.noConfusion
    refine .inl ⟨_, .fork hu (Finset.disjoint_singleton_left.mp hd) hw, ?_⟩
    exact addRows (afterNode L ht hu hg (.inl a)) a (hg (.inr ()))
      (subSupp ht (.inr ())) (subSupp hu (.inr ()))
  | join ht hr =>
    obtain ⟨g, hu, hg⟩ := matching F ht Kind.noConfusion
    exact .inl ⟨_, .join hu (joinReady F hr), dropRows (afterNode L ht hu hg ()) _⟩
  | @detach i a f _ ht hj =>
    obtain ⟨g, hu, hg⟩ := matching F ht Kind.noConfusion
    have ha : a ∈ (σ.setTree i (f ())).thr.dom := by
      rw [St.thr_dom_setTree]
      obtain ⟨tr, e⟩ := hj
      exact St.inl_mem_threads.mp (St.mem_threads.mpr ⟨tr.1, by rw [St.tree_inl, e]; rfl⟩)
    exact .inl ⟨_, .detach hu ((joinable L a).mp hj), detachRows (afterNode L ht hu hg ()) a ha⟩
  | @newlock i f _ a ht _ hw =>
    obtain ⟨g, hu, hg⟩ := matching F ht Kind.noConfusion
    exact .inl ⟨_, .newlock hu (Finset.disjoint_singleton_left.mp hd) hw,
      lockRows (afterNode L ht hu hg a) a .free⟩
  | acquire ht hl =>
    obtain ⟨g, hu, hg⟩ := matching F ht Kind.noConfusion
    exact .inl ⟨_, .acquire hu (L.locks ▸ hl), lockRows (afterNode L ht hu hg ()) _ .held⟩
  | release ht hl =>
    obtain ⟨g, hu, hg⟩ := matching F ht Kind.noConfusion
    exact .inl ⟨_, .release hu (L.locks ▸ hl), lockRows (afterNode L ht hu hg ()) _ .free⟩
  | destroy ht hl =>
    obtain ⟨g, hu, hg⟩ := matching F ht Kind.noConfusion
    exact .inl ⟨_, .destroy hu (L.locks ▸ hl), unlockRows (afterNode L ht hu hg ()) _⟩

theorem lift_aligned (L : Link R σ τ) (F : Link (Head p R) σ τ)
    (hs : M.PoolStep τ w B τ' w') (hd : Disjoint B (supp σ)) :
    ∃ σ', M.PoolStep σ w B σ' w' ∧ Link R σ' τ' := by
  rcases copyStep (rev L) (flatFaces (reverseHeads F)) hs hd with ⟨σ', hs', L'⟩ | h
  · exact ⟨σ', hs', rev L'⟩
  · obtain ⟨_, _, _, _, _, ht, hp, _⟩ := h
    obtain ⟨_, _, hh⟩ := findRow (reverseHeads F) ht
    exact Kind.noConfusion ((head_node hh).1.symm.trans hp)

theorem silent_step (hs : Silent p M w σ σ') : M.PoolStep σ w ∅ σ' w := by
  cases hs with
  | mk ht _ ha => exact .base ht ha (Finset.disjoint_empty_left _)

/-- Every observation strictly decreases the sum, regardless of scheduling. -/
theorem erase_silent (L : Link (Erases p) σ τ) (hs : Silent p M w σ σ') :
    Link (Erases p) σ' τ ∧ weight p σ' τ < weight p σ τ := by
  cases hs with
  | @mk i k v f b ht hp _ =>
    obtain ⟨u, hu, he⟩ := findRow L ht
    rcases erases_cases he with hh | ⟨k', v', g, eq, _, hg⟩
    · exact Kind.noConfusion ((head_node hh).1.symm.trans hp)
    · cases Tree.node_act_inj eq
      cases Tree.node_inj eq
      have hi := St.mem_threads.mpr ⟨_, ht⟩
      have hc := St.tree_setTree_self hi (subSupp ht b)
      constructor
      · refine ⟨by rw [St.lk_setTree, L.locks], fun a => by rw [St.mode_setTree, L.modes],
          by rw [St.threads_setTree, L.ids], ?_⟩
        intro j t d ht' hd
        by_cases e : j = i
        · subst j
          cases Option.some.inj (hc.symm.trans ht')
          cases Option.some.inj (hu.symm.trans hd)
          exact (hg b).1
        · rw [St.tree_setTree_of_ne e] at ht'
          exact L.atId ht' hd
      · unfold weight
        rw [St.threads_setTree]
        refine Finset.sum_lt_sum ?_ ⟨i, hi, ?_⟩
        · intro j _
          by_cases e : j = i
          · subst j
            rw [hc, ht, hu]
            exact (hg b).2.le
          · rw [St.tree_setTree_of_ne e]
        · rw [hc, ht, hu]
          exact (hg b).2

/-- With names fresh for both states a step is copied or is one observation. -/
theorem erase_step (L : Link (Erases p) σ τ) (hv : Valid p M σ w)
    (hs : M.PoolStep σ w B σ' w') (hd : Disjoint B (supp τ)) :
    (∃ τ', M.PoolStep τ w B τ' w' ∧ Link (Erases p) σ' τ') ∨
      (B = ∅ ∧ w' = w ∧ Silent p M w σ σ') := by
  rcases copyStep L (faces L) hs hd with h | ⟨i, k, v, f, b, ht, hp, ha, rfl⟩
  · exact .inl h
  · obtain ⟨b', e⟩ := hv _ _ (.refl _ _) i k v f ht hp
    obtain ⟨O, ho, hm, hsub, _⟩ := ha
    rw [Option.some.inj (ho.symm.trans e)] at hm
    obtain ⟨he, hj⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.mp hm)
    have hB : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun _ hi => Finset.disjoint_left.mp hj hi (hsub hi))
    cases hB
    cases he
    exact .inr ⟨rfl, rfl, .mk ht hp ⟨_, e, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩⟩

/-- Exhaust the pending observations, including those of children about to stop. -/
theorem normalize (L : Link (Erases p) σ τ) (hv : Valid p M σ w) :
    ∃ σ', Relation.ReflTransGen (Silent p M w) σ σ' ∧ Valid p M σ' w ∧
      Link (Erases p) σ' τ ∧ Link (Head p (Erases p)) σ' τ := by
  generalize he : weight p σ τ = n
  induction n using Nat.strong_induction_on generalizing σ with
  | ind n ih =>
    by_cases h : ∃ σ', Silent p M w σ σ'
    · obtain ⟨σ', hs⟩ := h
      obtain ⟨L', hl⟩ := erase_silent L hs
      obtain ⟨z, hz, rest⟩ := ih _ (he ▸ hl) L'
        (fun _ _ hr => hv _ _ (.step (silent_step hs) hr)) rfl
      exact ⟨z, hz.head hs, rest⟩
    · refine ⟨σ, .refl, hv, L, L.locks, L.modes, L.ids, ?_⟩
      intro i c d hc hd
      rcases (faces L).atId hc hd with hh | ⟨k, v, f, rfl, hp⟩
      · exact hh
      · obtain ⟨b, hb⟩ := hv _ _ (.refl _ _) i k v f hc hp
        exact (h ⟨_, .mk hc hp (b := b)
          ⟨_, hb, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩⟩).elim

private theorem copyFault (F : Faces p R σ τ)
    (safe : ∀ i k v f, σ.tree i = some (Tree.node ⟨.inl k, v⟩ f) →
      p k = .observe → M.step ⟨k, v⟩ w ≠ none) (hf : M.PoolFault σ w) :
    M.PoolFault τ w := by
  cases hf with
  | base ht ha =>
    obtain ⟨_, hu, _⟩ := matching F ht (fun e => safe _ _ _ _ ht e ha)
    exact .base hu ha
  | join ht hj =>
    obtain ⟨_, hu, _⟩ := matching F ht Kind.noConfusion
    exact .join hu (fun h => hj ((joinable F _).mpr h))
  | detach ht hj =>
    obtain ⟨_, hu, _⟩ := matching F ht Kind.noConfusion
    exact .detach hu (fun h => hj ((joinable F _).mpr h))
  | acquire ht hl =>
    obtain ⟨_, hu, _⟩ := matching F ht Kind.noConfusion
    exact .acquire hu (F.locks ▸ hl)
  | release ht hl =>
    obtain ⟨_, hu, _⟩ := matching F ht Kind.noConfusion
    exact .release hu (F.locks ▸ hl)
  | destroy ht hl =>
    obtain ⟨_, hu, _⟩ := matching F ht Kind.noConfusion
    exact .destroy hu (F.locks ▸ hl)

theorem erase_fault (L : Link (Erases p) σ τ) (hv : Valid p M σ w) (hf : M.PoolFault σ w) :
    M.PoolFault τ w := by
  refine copyFault (faces L) ?_ hf
  intro i k v f ht he hn
  obtain ⟨_, h⟩ := hv _ _ (.refl _ _) i k v f ht he
  cases h.symm.trans hn

theorem lift_fault (F : Link (Head p R) σ τ) (hf : M.PoolFault τ w) : M.PoolFault σ w := by
  refine copyFault (flatFaces (reverseHeads F)) ?_ hf
  intro i k v f ht he
  obtain ⟨_, _, hh⟩ := findRow (reverseHeads F) ht
  exact Kind.noConfusion ((head_node hh).1.symm.trans he)

omit [Infinite 𝔸] in
private theorem joinWait (F : Link (Head p R) σ τ) {a : 𝔸} (h : σ.JoinWait a) : τ.JoinWait a := by
  obtain ⟨hm, t, ht, hn⟩ := St.joinWait_iff.mp h
  obtain ⟨u, hu, hh⟩ := findRow F ht
  exact St.joinWait_iff.mpr ⟨(F.modes a).symm.trans hm, u, hu, fun he => hn (head_ended (head_flip hh) he)⟩

omit [Infinite 𝔸] in
private theorem enabled (F : Link (Head p R) σ τ) (h : σ.Enabled i) : τ.Enabled i := by
  obtain ⟨t, ht, he, hl, hj⟩ := h
  obtain ⟨u, hu, hh⟩ := findRow F ht
  refine ⟨u, hu, fun hn => he (head_ended (head_flip hh) hn), ?_, ?_⟩
  · rintro a g rfl
    obtain ⟨_, f, hf, _⟩ := head_node (head_flip hh)
    exact F.locks ▸ hl a f hf
  · rintro a g rfl ha
    obtain ⟨_, f, hf, _⟩ := head_node (head_flip hh)
    exact hj a f hf (joinWait (reverseHeads F) ha)

private theorem copyStuck (F : Link (Head p R) σ τ) (h : M.PoolStuck σ w) :
    M.PoolStuck τ w := by
  rcases h with ⟨hd, hn⟩ | ⟨i, k, v, f, ht, he⟩
  · exact .inl ⟨fun ⟨x, hx⟩ => hd ⟨x, done_of_aligned F x hx⟩,
      fun i hi => hn i (enabled (reverseHeads F) hi)⟩
  · obtain ⟨u, hu, hh⟩ := findRow F ht
    obtain ⟨_, g, rfl, _⟩ := head_node hh
    exact .inr ⟨i, k, v, g, hu, he⟩

theorem erase_stuck (L : Link (Erases p) σ τ) (hv : Valid p M σ w) (hs : M.PoolStuck σ w) :
    M.PoolStuck τ w := by
  rcases hs with ⟨hd, hn⟩ | ⟨i, k, v, f, ht, he⟩
  · have F : Link (Head p (Erases p)) σ τ := by
      refine ⟨L.locks, L.modes, L.ids, fun {i} _ _ ht hu => ?_⟩
      rcases (faces L).atId ht hu with hh | ⟨k, v, f, rfl, _⟩
      · exact hh
      · exact (hn i ⟨_, ht, St.enabledT_base _ _ _ _⟩).elim
    exact copyStuck F (.inl ⟨hd, hn⟩)
  · have hp : p k ≠ .observe := by
      intro hp
      obtain ⟨_, hb⟩ := hv _ _ (.refl _ _) i k v f ht hp
      exact Set.singleton_ne_empty _ (Option.some.inj (hb.symm.trans he))
    obtain ⟨g, hu, _⟩ := matching (faces L) ht hp
    exact .inr ⟨i, k, v, g, hu, he⟩

theorem lift_stuck (F : Link (Head p R) σ τ) (hs : M.PoolStuck τ w) :
    M.PoolStuck σ w := by
  exact copyStuck (reverseHeads F) hs

omit [Infinite 𝔸] in
theorem link_init (ht : HasSupp t) (hu : HasSupp u) (h : R t u) :
    Link R (St.init t) (St.init u) := by
  refine ⟨rfl, fun _ => rfl, rfl, ?_⟩
  intro i c d hc hd
  have hi := St.mem_threads.mpr ⟨_, hc⟩
  rw [St.threads_init, Finset.mem_singleton] at hi
  subst i
  rw [St.tree_init_main ht] at hc
  rw [St.tree_init_main hu] at hd
  exact (Option.some.inj hc) ▸ (Option.some.inj hd) ▸ h

/-- Even before the source catches up, every erased head is runnable. -/
theorem erased_kind (L : Link (Erases p) σ τ) (hv : Valid p M σ w)
    {a : (thrSig 𝔸 S).Act} {f : (thrSig 𝔸 S).R a → Thread 𝔸 S X}
    (ht : τ.tree i = some (Tree.node a f)) : classify p a.kind = .run := by
  obtain ⟨_, _, _, _, F⟩ := normalize L hv
  obtain ⟨_, _, hh⟩ := findRow (reverseHeads F) ht
  exact (head_node hh).1

end SSA.ExecGhost.Proofs
