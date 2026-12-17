module

public import Silmaril.SSA.RAOpenRuns.Simulation.Defs

/-! Two directions at the same SC state for Neel Krishnaswami’s non-atomic machines. -/

public section

namespace SSA.RAOpenRuns.Proofs

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {R : Over M Mem} {E : Pool.Env A W F X} {C : Plan S E} {u v : State S E Mem}
  {x y : Base S E} {b : Bool}

omit [Nominal A X] in
theorem erase_turn (ht : Turn R sem E u v) : (sys M sem E).step u.1 v.1 := by
  cases ht with
  | sync hf hs hb _ _ => exact .mk hf hs hb
  | act hf hp he hj eq hb hx hj' =>
    obtain ⟨V, m, ha, rfl⟩ := hx
    have hsc := (R.act_erase _ _ _ _ _ _ _ _ ha).1
    rw [eq] at hsc
    exact .mk hf (.base hp he hj hsc hj') hb

omit [Nominal A X] in
theorem erase_visit (hv : Visit R sem E C u b v) : (sys M sem E).move u.1 b v.1 := by
  cases hv with
  | sync hf hm hl hf' hb _ => exact .mk hf hm hl hf' hb
  | quiet hf hm he hf' hb _ _ => exact .mk hf hm (.quiet he) ⟨_, hf'⟩ hb

variable [MulAction (FinPerm A) E.Q] {D B : Finset A} {σ : Cfg A S W F X}
  {q : E.Q} {h : History A Mem} {t : A} {k : S.Kind} {a : S.Arg k}
  {κ : S.Ret k → Tree (thrSigF A F S).R X} {p : Part A W F}

/-- The local no-fault fact, not merely safety of the whole, is essential. -/
theorem safe_action (hr : Ready R sem E ((D, σ, q), h))
    (hp : σ.pool.val t = some (Tree.node ⟨.inl k, a⟩ κ, p)) :
    R.MR.step ⟨k, (a, h.view (.thr t))⟩ h.mem ≠ none := by
  have hn := not_thrFault_step (hr.sound.thread hp).1
  have hc := hr.current.cur (.thr t)
  rw [owned, Cfg.part_thr_of hp] at hc
  obtain ⟨u, ⟨g, hg⟩, he, hu⟩ := hc
  exact R.act_safe k a hu (join_comm hg) (he.symm ▸ hn)

private theorem allowed {w w' : W} {z : S.Ret k}
    (hr : Ready R sem E ((D, σ, q), h))
    (hp : σ.pool.val t = some (Tree.node ⟨.inl k, a⟩ κ, p)) (ha : M.ActStep ⟨k, a⟩ w B z w') :
    (Command.act k a z).Allowed M D (D ∪ (supp w ∪ supp (z, w')) ∪ supp w) B p.1 w w' := by
  have ht := hr.sound.thread hp
  refine ⟨supp_subset (Tree.supports_node_arg (S := thrSigF A F S) (k := .inl k) ht.2), ?_, not_thrFault_step ht.1, ha⟩
  rw [supp_prod]
  exact (Finset.subset_union_left.trans Finset.subset_union_right).trans
    (Finset.subset_union_right.trans Finset.subset_union_left)

theorem ready_turn (hr : Ready R sem E u) (ht : Turn R sem E u v) : Ready R sem E v := by
  have se := erase_turn ht
  refine ⟨Known.step R.sc_w1 hr.known se, hr.sound.step se, ?_⟩
  cases ht with
  | sync hf hs hb hn eq =>
    obtain ⟨_, hf'⟩ := hs.fits ⟨_, hf⟩
    exact sync_current hr.current (Finset.subset_union_left.trans Finset.subset_union_left)
      (thread_moves hs hf hn eq) hf.prod hf'.prod
  | @act D B σ q t p e z p' h h' k a b κ hf ht he hj eq hb hx hj' =>
    have hsc : M.ActStep ⟨k, a⟩ z.1 B b (R.erase h'.mem) := by
      obtain ⟨_, _, act, rfl⟩ := hx
      rw [← eq]
      exact (R.act_erase _ _ _ _ _ _ _ _ act).1
    have hi := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
    have ep : owned σ (E.part q) (.thr t) = p.1 := congrArg Prod.fst (Cfg.part_thr_of ht)
    have ha := allowed hr ht hsc
    refine execute_current hr.current (Finset.subset_union_left.trans Finset.subset_union_left) hi
      (by rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hi]) ?_ (product he)
      (by rw [ep, eq]; exact hj.1) hj' ?_ (by rw [ep, eq]; exact ha) (by rwa [ep])
    · funext i
      by_cases hi : i = .thr t <;> simp [owned, Cfg.part_setThr, hi]
    · rw [supp_prod, R.sc_w1 _ _ _ hj']
      intro x hx
      simp [hx]

theorem lift_turn (hr : Ready R sem E (x, h)) (s : (sys M sem E).step x y) :
    ∃ h', Turn R sem E (x, h) (y, h') := by
  cases s with
  | @mk D σ σ' q t B N z hf hs hb =>
    have liftSync (a : A) (hn : B = ∅ ∨ B = {a}) (he : (threadRoute σ t a).isSome) :
        ∃ h', Turn R sem E ((D, σ, q), h) ((D ∪ N ∪ supp z.1, σ', q), h') := by
      obtain ⟨r, he⟩ := Option.isSome_iff_exists.mp he
      exact ⟨_, .sync hf hs hb hn he⟩
    cases hs with
    | base hp he hj ha hj' =>
      have mem := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hp)
      have j := BigJoin.of_take mem he (by rw [Cfg.part_thr_of hp]; exact hj)
      obtain rfl := j.func hf.prod
      have eq := hr.current.whole.func (product hf.prod)
      have hv := hr.current.cur (.thr t)
      rw [owned, Cfg.part_thr_of hp] at hv
      have had := allowed hr hp ha
      obtain ⟨h', ex, e⟩ := execute_exists hv (hr.current.views _) hr.current.memory
        (hb.mono_right Finset.subset_union_left) (eq.symm ▸ hj.1) hj' (eq.symm ▸ had)
      rw [← e] at hj' ⊢
      exact ⟨h', .act hf hp he hj eq hb ex hj'⟩
    | newlock hp _ | fork hp _ _ _ _ _ _ _ _ =>
      apply liftSync _ (.inr rfl)
      simp [threadRoute, hp, Tree.elim_node]
    | ret hp =>
      apply liftSync t (.inl rfl)
      simp [threadRoute, hp, Tree.elim_ret]
    | join hp _ | acquire hp _ | release hp _ | destroy hp _ | detach hp _
    | stop hp _ _ _ | stopRest hp _ _ _ _ =>
      apply liftSync t (.inl rfl)
      simp [threadRoute, hp, Tree.elim_node]

omit [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem common {g g' z z' : Part A W F}
    (hf : FitsAt sem σ g z) (hf' : FitsAt sem σ g' z') :
    ∃ f, BigJoin (owned σ g) (σ.slots.erase .env) f ∧ Join g.1 f z.1 ∧ Join g'.1 f z'.1 := by
  obtain ⟨e, he, hj⟩ := hf.prod.take Cfg.env_mem_slots
  obtain ⟨e', he', hj'⟩ := hf'.prod.take Cfg.env_mem_slots
  rw [Cfg.part_env σ g g'] at he'
  obtain rfl := he.update_erase.func he'
  exact ⟨_, product he, hj.1, hj'.1⟩

theorem ready_visit (hc : Compatible M E C) (hr : Ready R sem E u)
    (hv : Visit R sem E C u b v) : Ready R sem E v := by
  have sm := erase_visit hv
  have hk := Known.move hr.known sm
  refine ⟨hk, hr.sound.move sm, ?_⟩
  cases hv with
  | sync hf _ mv hf' _ he =>
    obtain ⟨_, hz⟩ := hf'
    exact sync_current hr.current (Finset.subset_union_left.trans Finset.subset_union_left)
      (observer_moves mv he) hf.prod hz.prod
  | @quiet D B N σ q q' b z z' h h' hf hm _ hf' hb ex eq' =>
    obtain ⟨f, frame, j, j'⟩ := common hf hf'
    have eq : R.erase h.mem = z.1 := hr.current.whole.func (product hf.prod)
    have ha := hc _ _ _ _ _ _ _ _ _ hr.known.env hr.known.state hm hb j j'
    have hn := hk.supp_whole hf'
    rw [R.sc_w1 _ _ _ j'] at hn
    refine execute_current hr.current (Finset.subset_union_left.trans Finset.subset_union_left)
      Cfg.env_mem_slots rfl ?_ frame (eq.symm ▸ j) (eq'.symm ▸ j')
      (Finset.subset_union_left.trans hn) ?_ ex
    · funext i
      by_cases hi : i = .env
      · subst i; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne hi, owned, Cfg.part_env σ (E.part q) (E.part q'),
          Function.update_of_ne hi]
        rfl
    · rw [eq, eq']; exact ha

theorem lift_visit (hc : Compatible M E C) (hr : Ready R sem E (x, h))
    (s : (sys M sem E).move x b y) : ∃ h', Visit R sem E C (x, h) b (y, h') := by
  cases s with
  | @mk D σ σ' q q' B N l z hf hm mv hf' hb =>
    cases eq : observerRoute σ l with
    | some r => exact ⟨_, .sync hf hm mv hf' hb eq⟩
    | none =>
      have hl : l = .quiet := by
        cases l with
        | quiet => rfl
        | node l => cases l <;> cases eq
        | cont => cases eq
      subst l
      obtain ⟨rfl, he⟩ := mv.quiet_inv
      obtain ⟨z', hf'⟩ := hf'
      obtain ⟨_, _, j, j'⟩ := common hf hf'
      have e : R.erase h.mem = z.1 := hr.current.whole.func (product hf.prod)
      have ha := hc _ _ _ _ _ _ _ _ _ hr.known.env hr.known.state hm hb j j'
      obtain ⟨h', ex, eq'⟩ := execute_exists (hr.current.cur .env) (hr.current.views .env)
        hr.current.memory (hb.mono_right Finset.subset_union_left) (e.symm ▸ j) j' (e.symm ▸ ha)
      exact ⟨h', .quiet hf hm he hf' hb ex eq'⟩

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem project (R : Over M Mem) (C : Plan S E) :
    Sys.Sim (system R sem E C) (sys M sem E) (fun u x => u.1 = x) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u _ v rfl ht
    exact ⟨_, erase_turn ht, rfl⟩
  · rintro u _ b v rfl hv
    exact ⟨b, _, erase_visit hv, id, rfl⟩
  · rintro u _ rfl hb
    exact hb

theorem replay (R : Over M Mem) (hc : Compatible M E C) :
    Sys.Sim (sys M sem E) (system R sem E C) (fun x u => x = u.1 ∧ Ready R sem E u) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, h⟩ y ⟨rfl, hr⟩ s
    obtain ⟨h', ht⟩ := lift_turn hr s
    exact ⟨_, ht, rfl, ready_turn hr ht⟩
  · rintro _ ⟨x, h⟩ b y ⟨rfl, hr⟩ s
    obtain ⟨h', hv⟩ := lift_visit hc hr s
    exact ⟨b, _, hv, id, rfl, ready_visit hc hr hv⟩
  · rintro _ u ⟨rfl, _⟩ hb
    exact hb

theorem ready_reach (hc : Compatible M E C) (hr : Ready R sem E u)
    (run : (system R sem E C).Reach u v) : Ready R sem E v := by
  induction run with
  | refl => exact hr
  | tail _ s ih =>
    rcases s with ht | ⟨_, hv⟩
    · exact ready_turn ih ht
    · exact ready_visit hc ih hv

theorem dead_iff (hc : Compatible M E C) (hr : Ready R sem E u) :
    (system R sem E C).Dead u ↔ (sys M sem E).Dead u.1 := by
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun y hy => ?_⟩
    rcases hy with ht | ⟨b, hv⟩
    · obtain ⟨_, s⟩ := lift_turn hr ht
      exact h _ (.inl s)
    · obtain ⟨_, s⟩ := lift_visit hc hr hv
      exact h _ (.inr ⟨b, s⟩)
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun v hv => ?_⟩
    rcases hv with ht | ⟨b, hv⟩
    · exact h _ (.inl (erase_turn ht))
    · exact h _ (.inr ⟨b, erase_visit hv⟩)

theorem no_fault (hc : Compatible M E C) (hr : Ready R sem E u)
    (run : (system R sem E C).Reach u v) : ¬ FaultAt R sem E v := by
  have hv := ready_reach hc hr run
  rintro (hf | ⟨_, _, _, _, _, hp, hf⟩)
  · exact hv.sound.here.nofault hf.lfault
  · exact safe_action hv hp hf

end SSA.RAOpenRuns.Proofs
