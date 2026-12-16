module

public import Silmaril.Proofs.SSA.ParallelAudit.Release.Map
import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, Threads §10.5.
Match steps in stationary environments until some thread reaches a
distinguished node. From then on neither pool can exit and each can
diverge. The argument does not transport open observations past that node. -/

public section

universe u

namespace SSA.Pool.ReleaseProofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 Fml X Y : Type u} {S : ActSig.{u}}
local notation "U" => thrSigF 𝔸 Fml S
local notation "Tr" => Tree (ActSig.R (thrSigF 𝔸 Fml S))

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {W : Type u} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {D D' B : Finset 𝔸} {g p : Part 𝔸 W Fml} {σ τ σ' : Cfg 𝔸 S W Fml X}
  {f : Fml → Option S.Act}

private def Pending (M : Machine 𝔸 S W) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∃ i p, σ.pool.val i = some (⊥, p) ∨
    ∃ a, σ.pool.val i = some (last true a, p) ∧ ∀ w, M.step a w ≠ none → ∃ b v, M.ActStep a w ∅ b v

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem untouched {i t : 𝔸} {N : Finset 𝔸} (st : Step M sem σ g t B N σ')
    (ne : i ≠ t) (hi : i ∈ σ.pool.dom) : σ'.pool.val i = σ.pool.val i := by
  cases st <;>
    simp_all [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setRest, Cfg.setTok, Cfg.dropTok]
  rw [FMap.val_insert_of_ne _ (by rintro rfl; contradiction)]

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem Pending.no_exit (st : RunG M sem g D σ B D' σ') (hp : Pending M σ) : σ'.pool.dom ≠ ∅ := by
  induction st with
  | refl =>
    obtain ⟨t, p, ht | ⟨_, ht, _⟩⟩ := hp <;>
      exact Finset.Nonempty.ne_empty ⟨t, (FMap.hdom _ _).mpr (ht.trans_ne (Option.some_ne_none _))⟩
  | step hs _ ih =>
    apply ih
    obtain ⟨t, p, ht⟩ := hp
    cases hs with
    | @mk _ s _ _ _ _ h _ =>
      by_cases eq : t = s
      · subst s
        rcases ht with ht | ⟨⟨k, v⟩, ht, _⟩
        · exact (h.not_bot ht).elim
        obtain ⟨_, _, _, _, h', _, _, _, _, _, rfl⟩ := h.base_inv ht
        exact ⟨t, (h', p.2), .inl (FMap.val_insert_self ..)⟩
      · rcases ht with ht | ⟨a, ht, ha⟩
        · exact ⟨t, p, .inl ((untouched h eq ((FMap.hdom _ _).mpr (ht.trans_ne (Option.some_ne_none _)))).trans ht)⟩
        · exact ⟨t, p, .inr ⟨a, (untouched h eq ((FMap.hdom _ _).mpr (ht.trans_ne (Option.some_ne_none _)))).trans ht, ha⟩⟩

private theorem Pending.div (hp : Pending M σ) (hs : Good M sem D σ g) : DivG M sem g D σ := by
  refine ⟨fun D σ => Pending M σ ∧ Good M sem D σ g, ⟨hp, hs⟩, ?_⟩
  rintro D σ ⟨⟨i, p, ht | ⟨⟨k, v⟩, ht, enabled⟩⟩, safe⟩
  · exact .inl ⟨i, p, ht⟩
  obtain ⟨z, hz⟩ := safe.fits
  obtain ⟨e, prod, j⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr ((FMap.hdom _ _).mpr (ht.trans_ne (Option.some_ne_none _))))
  rw [Cfg.part_thr_of ht] at j
  obtain ⟨nf, ok⟩ := (safe.safe _ _ _ ht).unfold.base k v _ rfl _ _ j.1
  obtain ⟨b, w, act⟩ := enabled z.1 nf
  obtain ⟨q, hq, _⟩ := ok ∅ b w act (Finset.disjoint_empty_left _)
  have step := Step.base (sem := sem) ht prod j act hq
  refine .inr ⟨∅, _, _, .mk hz step (Finset.disjoint_empty_left _), ?_, ?_⟩
  · exact ⟨i, (q, p.2), .inl (FMap.val_insert_self ..)⟩
  · exact (Good.step safe step (Finset.disjoint_empty_left _)).mono Finset.subset_union_left

private def Pair (f : Fml → Option S.Act) (l r : Bool) (x y : Tr X) : Prop :=
  ∃ t, x = restore f l t ∧ y = restore f r t

variable {l r : Bool}
  (ready : ∀ φ a, f φ = some a → ∀ w, M.step a w ≠ none → ∃ b v, M.ActStep a w ∅ b v)

include ready

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Fml] in
private theorem matched (hr : PRel (Pair f l r) Eq σ τ) :
    Pending M σ ∧ Pending M τ ∨
    ∀ t c d p, σ.pool.val t = some (c, p) → τ.pool.val t = some (d, p) → Head (Pair f l r) Eq c d := by
  by_cases h : Pending M σ ∧ Pending M τ
  · exact .inl h
  right
  intro t c d p hc hd
  obtain ⟨u, hu, he⟩ := hr.thr hc
  obtain rfl := congrArg Prod.fst (Option.some.inj (hd.symm.trans hu))
  obtain ⟨s, rfl, rfl⟩ := he
  rcases Tree.cases s with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [map_bot] at hc hd
    exact (h ⟨⟨t, p, .inl hc⟩, ⟨t, p, .inl hd⟩⟩).elim
  · rw [map_ret, map_ret]
    exact .ret rfl
  rw [map_node] at hc hd
  cases tagAt : tag f a with
  | none =>
    rw [map_node, map_node, tagAt, Option.elim_none, Option.elim_none]
    exact .node fun z => ⟨κ z, rfl, rfl⟩
  | some x =>
    rw [tagAt, Option.elim_some] at hc hd
    have act : ∃ φ, f φ = some x := by
      rcases a with ⟨k | k, v⟩
      · cases tagAt
      · cases k <;> first | cases tagAt | exact ⟨v, tagAt⟩
    obtain ⟨φ, he⟩ := act
    have hp : ∀ (bit : Bool) (ξ : Cfg 𝔸 S W Fml X),
        ξ.pool.val t = some (last bit x, p) → Pending M ξ := by
      intro bit ξ e
      cases bit
      · exact ⟨t, p, .inl e⟩
      · exact ⟨t, p, .inr ⟨x, e, ready φ x he⟩⟩
    exact (h ⟨hp l σ hc, hp r τ hd⟩).elim

omit ready [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem match_step (hr : PRel (Pair f l r) Eq σ τ)
    (heads : ∀ t c d p, σ.pool.val t = some (c, p) → τ.pool.val t = some (d, p) → Head (Pair f l r) Eq c d)
    (st : GStep M sem g D σ B D' σ') :
    ∃ τ', GStep M sem g D τ B D' τ' ∧ PRel (Pair f l r) Eq σ' τ' := by
  cases st with
  | mk fit step dis =>
    obtain ⟨τ', st', h'⟩ := step.rel hr (fun c d p hc hd _ => heads _ c d p hc hd)
    exact ⟨τ', .mk (hr.fitsAt fit) st' dis, h'⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem exits (run : RunG M sem g D σ B D' σ') (done : σ'.pool.dom = ∅)
    (hr : PRel (Pair f l r) Eq σ τ) : RunG M sem g D τ B D' σ' := by
  induction run generalizing τ with
  | refl => rw [hr.eq_of_dom_empty done]; exact .refl ..
  | step st tail ih =>
    rcases matched ready hr with hp | heads
    · exact (hp.1.no_exit (.step st tail) done).elim
    obtain ⟨τ', step, h⟩ := match_step hr heads st
    exact .step step (ih done h)

private theorem div (hr : PRel (Pair f l r) Eq σ τ) (hg : Good M sem D τ g)
    (hd : DivG M sem g D σ) : DivG M sem g D τ := by
  refine ⟨fun D τ => DivG M sem g D τ ∨
    ∃ σ, PRel (Pair f l r) Eq σ τ ∧ Good M sem D τ g ∧ DivG M sem g D σ,
    .inr ⟨σ, hr, hg, hd⟩, ?_⟩
  rintro D τ h
  have follow : ∀ {I : Finset 𝔸 → Cfg 𝔸 S W Fml X → Prop},
      (∀ E ξ, DivG M sem g E ξ → I E ξ) → DivG M sem g D τ →
        (∃ t p, τ.pool.val t = some (⊥, p)) ∨ ∃ B E ξ, GStep M sem g D τ B E ξ ∧ I E ξ := by
    rintro I use ⟨J, init, more⟩
    rcases more D τ init with bot | ⟨B, E, ξ, st, h⟩
    · exact .inl bot
    · exact .inr ⟨B, E, ξ, st, use E ξ ⟨J, h, more⟩⟩
  rcases h with dv | ⟨σ, hr, hg, I, init, more⟩
  · exact follow (fun _ _ => .inl) dv
  rcases matched ready hr with hp | heads
  · exact follow (fun _ _ => .inl) (hp.2.div hg)
  rcases more D σ init with ⟨i, p, bot⟩ | ⟨B, E, ξ, st, h⟩
  · obtain ⟨_, hd, _⟩ := hr.thr bot
    have same := heads _ _ _ _ bot hd
    generalize hb : (⊥ : Tr X) = s at same
    cases same with
    | ret _ => exact (Tree.bot_ne_ret _ hb).elim
    | node _ => exact (Tree.bot_ne_node _ _ hb).elim
  obtain ⟨τ', step, h'⟩ := match_step hr heads st
  refine .inr ⟨B, E, τ', step, .inr ⟨ξ, h', ?_, I, h, more⟩⟩
  cases step with
  | mk _ st dis => exact (Good.step hg st (dis.mono_right Finset.subset_union_left)).mono Finset.subset_union_left

/-- Transport complete runs, keeping even their raw bound names, and
possible divergence. A partial run that blocks need not be matched. -/
private theorem closed_le [Nonempty Fml] (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {c d : Tr X} {h j w : W}
    (hc : SafeRet M sem D c ((h, emp) : Part 𝔸 W Fml)) (hd : SafeRet M sem D d ((h, emp) : Part 𝔸 W Fml))
    (hr : Pair f l r c d) (hh : supp h ⊆ D) (hj : Join h j w) :
    OutLe (M.withSched.out (run (St.init (Tree.forget c))) w)
      (M.withSched.out (run (St.init (Tree.forget d))) w) := by
  obtain ⟨i, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  let k : Part 𝔸 W Fml := (h, emp)
  let g : Part 𝔸 W Fml := (j, emp)
  have hi : i ∈ insert i D := Finset.mem_insert_self ..
  have tok : (emp : Tok 𝔸 Fml).2.2.dom ⊆ insert i D := Finset.empty_subset _
  have fit (v : Tr X) : FitsAt sem (Cfg.closed i v k) g (w, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed ⟨hj, join_emp _⟩
  have rel : PRel (Pair f l r) Eq (Cfg.closed i c k) (Cfg.closed i d k) :=
    prel_one_of _ i hr k none
  have sc := hc.mono (Finset.subset_insert i D)
  have sd := hd.mono (Finset.subset_insert i D)
  refine ⟨_, _, out_eq_some (safeD_not_faults hE hW hc hh hj),
    out_eq_some (safeD_not_faults hE hW hd hh hj), ?_⟩
  rintro o (⟨z, hz, rfl⟩ | ⟨dv, rfl⟩)
  · obtain ⟨B, D', σ, x, p, w', τ, path, done, rest⟩ := (exitsTo_closed_iff hE sc (fit c) tok hi).mp hz
    exact .inl ⟨z, (exitsTo_closed_iff hE sd (fit d) tok hi).mpr
      ⟨B, D', σ, x, p, w', τ, exits ready path done rel, done, rest⟩, rfl⟩
  · have good : Good M sem (insert i D) (Cfg.closed i d k) g :=
      good_one_of_safeD sd (Finset.Subset.refl _) (stopOk_empty none) ⟨_, fit d⟩
    have dc := (diverges_closed_iff hE sc (fit c) tok hi).mp dv
    exact .inr ⟨(diverges_closed_iff hE sd (fit d) tok hi).mpr (div ready rel good dc), rfl⟩

theorem closed_eq [Nonempty Fml] (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tr X} {h j w : W}
    (hc : SafeRet M sem D (restore f l c) ((h, emp) : Part 𝔸 W Fml))
    (hd : SafeRet M sem D (restore f r c) ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hj : Join h j w) :
    M.withSched.out (run (St.init (Tree.forget (restore f l c)))) w =
      M.withSched.out (run (St.init (Tree.forget (restore f r c)))) w := by
  obtain ⟨_, _, e₁, e₂, le⟩ := closed_le ready hE hW hc hd ⟨c, rfl, rfl⟩ hh hj
  obtain ⟨_, _, e₃, e₄, ge⟩ := closed_le ready hE hW hd hc ⟨c, rfl, rfl⟩ hh hj
  obtain rfl := Option.some.inj (e₁.symm.trans e₄)
  obtain rfl := Option.some.inj (e₂.symm.trans e₃)
  rw [e₁, e₂, Set.Subset.antisymm le ge]

end SSA.Pool.ReleaseProofs
