module

public import Silmaril.Proofs.SSA.Refinement.NoFault.Bottom
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms

/-!
# Nonblocking runs and the two rigid bounds

The return and renaming proof adapts Silmaril’s `Refinement.Observations`
to an arbitrary domain, using the nonblocking lemma shared with bottom.
Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.5(ii), 4.11, revision
`a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.NoFault.Proofs

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {σ : Cfg A S W F X} {T : Tbl A W F} {t : A} {o : Option F} {x : X}

variable {v : Finset A × Cfg A S W F X × E.Q}
variable {L : Set (Tree (thrSigF A F S).R X)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem return_step (hs : (sys M sem E).step (D, Cfg.one T t (Tree.ret x) p o, q) v) :
    ∃ z, FitsAt sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q) z ∧
      v = (D ∪ supp z.1, Cfg.oneRet T t x p o, q) := by
  cases hs with
  | @mk _ _ _ _ a _ _ z hf step _ =>
    obtain rfl : a = t := Finset.mem_singleton.mp step.mem_pool
    obtain ⟨_, rfl, rfl⟩ := step.ret_inv (FMap.val_single_self _ _)
    exact ⟨z, hf, by rw [Finset.union_empty, Cfg.one_dropThr_putOut]⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem return_enabled (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q)) :
    ∃ v, (sys M sem E).step (D, Cfg.one T t (Tree.ret x) p o, q) v := by
  obtain ⟨_, hz⟩ := hf
  exact ⟨_, .mk hz (.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem empty_no_step (he : σ.pool.dom = ∅) : ¬ (sys M sem E).step (D, σ, q) v := by
  intro hs
  cases hs with
  | mk _ st _ => exact Finset.notMem_empty _ (he ▸ st.mem_pool)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem return_shape (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.ret x) p o, q) v) :
    (∃ T', v.2.1 = Cfg.one T' t (Tree.ret x) p o ∧ Fits sem v.2.1 (E.part v.2.2)) ∨
      v.2.1.pool.dom = ∅ := by
  induction hr with
  | refl => exact .inl ⟨T, rfl, hf⟩
  | @tail w v _ tr ih =>
    obtain ⟨D', ρ, q'⟩ := w
    rcases ih with ⟨T', rfl, _⟩ | he
    · rcases tr with hs | ⟨_, hm⟩
      · obtain ⟨_, _, rfl⟩ := return_step hs
        exact .inr rfl
      · obtain ⟨T'', eq, fit, _⟩ := copy_move hm (Tree.ret x)
        exact .inl ⟨T'', eq, fit⟩
    · rcases tr with hs | ⟨_, hm⟩
      · exact (empty_no_step he hs).elim
      · cases hm with
        | mk _ _ act _ _ => exact .inr ((congrArg FMap.dom act.pool_eq).trans he)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem return_no_test (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q))
    (sep : Separates tests) {P : Test A S W F X} (hP : P ∈ tests) {q' : E.Q} :
    ¬ At M sem P E D (Cfg.one T t (Tree.ret x) p o) q q' := by
  rintro ⟨D', ρ, hr, hl, _, test⟩
  rcases return_shape hf hr with ⟨T', rfl, fit⟩ | he
  · obtain ⟨v, hs⟩ := return_enabled (M := M) (D := D') fit
    have hn : ¬ Disabled (sys M sem E) (D', Cfg.one T' t (Tree.ret x) p o, q') :=
      fun h => h v (.inl hs)
    rw [eq_false hn] at test
    exact sep.rejects P hP _ _ _ _ _ test
  · exact hl he

omit [∀ k, Nominal A (S.Arg k)] in
theorem avoids_ret (sep : Separates tests) : Avoids M sem tests Sp s (Tree.ret x) p :=
  fun _ _ _ _ _ _ _ _ _ _ hf _ hp _ => return_no_test hf sep hp

-- The return's self-comparison in the released order rules out divergence.
-- No safety assumption about the lower tree enters this argument.
private theorem ret_no_div (hx : Supports (↑s : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q)) {q' : E.Q} :
    ¬ DivAt M sem E D (Cfg.one T t (Tree.ret x) p o) q q' := by
  rintro ⟨_, _, run, dv⟩
  have self : Observations.Order M sem {dead} Sp s (Tree.ret x) (Tree.ret x) p :=
    Observations.Order.refl (Machine.safeD_retRev hx (Set.mem_univ _))
  exact (self.progress dead_laws.2 hd hk ho hf run).1 dv

theorem progress (sep : Separates tests) (h : On M sem tests L Sp s c (Tree.ret x) p)
    (hx : Supports (↑s : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) v) :
    ¬ (sys M sem E).Div v ∧ (v.2.1.pool.dom ≠ ∅ → ∃ w, (sys M sem E).step v w) := by
  have nd : ¬ (sys M sem E).Div v := fun dv =>
    ret_no_div hx hd hk ho (fits_one_iff.mp hf) (h.shows.divAt E D q t T o hd hk ho hf _ ⟨_, _, hr, dv⟩)
  exact ⟨nd, fun hl => enabled sep (avoids Set.Subset.rfl h (avoids_ret sep)) hd hk ho hf hr hl
    (fun hb => nd (.of_bot hb))⟩

-- With no autonomous divergence some finite sequence of steps exhausts the steps.
private theorem terminal {U : Type*} {L : Sys U} {u : U} (nd : ¬ L.Div u) :
    ∃ v, L.SReach u v ∧ ¬ ∃ w, L.step v w := by
  by_contra hn
  apply nd
  refine ⟨L.SReach u, .refl, fun v hv => .inr ?_⟩
  have : ∃ w, L.step v w := by
    by_contra stop
    exact hn ⟨v, hv, stop⟩
  obtain ⟨w, step⟩ := this
  exact ⟨w, step, hv.tail step⟩

omit [∀ k, Nominal A (S.Arg k)] in
theorem avoids_dead_iff :
    Avoids M sem {dead} Sp s c p ↔
      ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
        s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
        ∀ v, (sys M sem E).Reach (D, Cfg.one T t c p o, q) v →
          v.2.1.pool.dom ≠ ∅ → ¬ v.2.1.AtBot → ∃ w, (sys M sem E).step v w := by
  constructor
  · exact fun h _ _ _ _ _ _ _ hd hk ho hf _ hr live nb => enabled dead_laws.2 h hd hk ho hf hr live nb
  · rintro h E _ B q t T o hd hk ho hf _ rfl q' ⟨_, _, run, live, nb, no⟩
    obtain ⟨_, st⟩ := h E B q t T o hd hk ho hf _ run live nb
    exact no _ (.inl st)

omit [∀ k, Nominal A (S.Arg k)] in
theorem nbU (h : Avoids M sem {dead} Sp s c p) : NbU M sem Sp s c p := by
  rintro E _ B q t T o hd hk ho hf q' ⟨K, τ, run⟩
  by_cases dv : DivAt M sem E B (Cfg.one T t c p o) q q'
  · exact .inr dv
  obtain ⟨⟨K', τ', r⟩, tail, stop⟩ := terminal (u := (K, τ, q')) (fun e => dv ⟨_, _, run, e⟩)
  have e : r = q' := sreach_env tail
  subst r
  have hr := run.trans tail.reach
  have nb : ¬ τ'.AtBot := fun hb => dv ⟨_, _, hr, .of_bot hb⟩
  have he : τ'.pool.dom = ∅ := by
    by_contra live
    exact stop (enabled dead_laws.2 h hd hk ho hf hr live nb)
  exact .inl ⟨_, he, _, hr⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem freeze (hr : (sys M sem E).SReach (D, σ, q) v) :
    (sys M sem (E.halt (fun _ => True))).Reach (D, σ, (q, true))
      (v.1, v.2.1, (v.2.2, true)) := by
  induction hr with
  | refl => exact .refl _
  | tail _ hs ih =>
    cases hs with
    | mk hf st fresh => exact ih.trans (.step (.mk hf st fresh))

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem frozen_return {τ : Cfg A S W F X}
    (he : Ends M sem (E.halt (fun _ => True)) D (Cfg.one T t (Tree.ret x) p o)
      (q, true) τ (q, true)) : τ = Cfg.oneRet T t x p o := by
  obtain ⟨he, _, hr⟩ := he
  rcases hr.cases_head with eq | ⟨_, hs | ⟨_, hm⟩, rest⟩
  · have e := congrArg (fun u => u.2.1.pool.dom) eq
    exact (Finset.singleton_ne_empty t (e.trans he)).elim
  · obtain ⟨_, _, rfl⟩ := return_step hs
    rcases rest.cases_head with eq | ⟨_, hs | ⟨_, hm⟩, _⟩
    · exact (congrArg (fun u => u.2.1) eq).symm
    · exact (not_step_oneRet hs).elim
    · cases hm with
      | mk _ mv _ _ _ => cases mv.1
  · cases hm with
    | mk _ mv _ _ _ => cases mv.1

theorem finish (sep : Separates tests) (h : On M sem tests L Sp s c (Tree.ret x) p)
    (hx : Supports (↑s : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).SReach (D, Cfg.one T t c p o, q) v) :
    ∃ D', (sys M sem E).SReach v (D', Cfg.oneRet T t x p o, q) := by
  obtain ⟨⟨D', τ, q'⟩, tail, stop⟩ := terminal (progress sep h hx hd hk ho hf hr.reach).1
  have run : (sys M sem E).SReach (D, Cfg.one T t c p o, q) (D', τ, q') :=
    Relation.ReflTransGen.trans hr tail
  have e : q' = q := sreach_env run
  subst q'
  have empty : τ.pool.dom = ∅ := by
    by_contra hl
    exact stop ((progress sep h hx hd hk ho hf run.reach).2 hl)
  have eq := frozen_return (h.shows.ends (E.halt (fun _ => True)) D (q, true) t T o
    hd (start_halt hk true) ho hf τ (q, true) ⟨empty, D', freeze run⟩)
  exact ⟨D', eq ▸ tail⟩

private abbrev State (S : ActSig.{u}) (E : Pool.Env A W F X) :=
  Finset A × Cfg A S W F X × E.Q

-- Before return, replay moves exactly. After return, carry a permutation
-- fixing the original start and a finite set of extra known names.
private inductive Replay (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    [MulAction (FinPerm A) E.Q] (D : Finset A) (t : A) (x : X)
    (c : Tree (thrSigF A F S).R X) (p : Part A W F) (o : Option F) :
    State S E → State S E → Prop
  | before {B : Finset A} {T : Tbl A W F} {q : E.Q} : D ⊆ B → Known E B (Cfg.one (S := S) T t (Tree.ret x) p o) q →
      Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q) →
      Replay sem E D t x c p o (B, Cfg.one T t (Tree.ret x) p o, q) (B, Cfg.one T t c p o, q)
  | after {B : Finset A} {u v : State S E} : MoreRel E D B u v → Replay sem E D t x c p o u v

variable (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hW hE hsem in
private theorem replay_move (he : E.Named D) {u v u' : State S E} {b : Bool}
    (rel : Replay sem E D t x c p o u v) (hm : (sys M sem E).move u b u') :
    ∃ b' v', (sys M sem E).move v b' v' ∧ (b = true → b' = true) ∧
      Replay sem E D t x c p o u' v' := by
  cases rel with
  | before sub known _ =>
    obtain ⟨B', τ, q'⟩ := u'
    obtain ⟨_, rfl, fit, mv⟩ := copy_move hm c
    exact ⟨b, _, mv, id, .before (sub.trans (reach_names (.move hm))) (Known.move known hm) fit⟩
  | after h =>
    obtain ⟨b', v', mv, mark, rel'⟩ := (more_sim hW hE hsem he _).move _ _ _ _ h hm
    exact ⟨b', v', mv, mark, .after rel'⟩

include hW hE hsem in
private theorem replay_step (he : E.Named D) (hd : s ⊆ D) (ho : StopOk sem Sp o)
    (sep : Separates tests) (h : On M sem tests L Sp s c (Tree.ret x) p)
    (hx : Supports (↑s : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    {u v u' : State S E} (rel : Replay sem E D t x c p o u v) (hs : (sys M sem E).step u u') :
    ∃ v', (sys M sem E).Reach v v' ∧ Replay sem E D t x c p o u' v' := by
  cases rel with
  | @before B T q sub known fit =>
    have k := Known.step hW known hs
    obtain ⟨z, hz, rfl⟩ := return_step hs
    have suppz := Cfg.supports_prod known.pool
      (supports_iff_supp.mpr (known.env.supp_part (Finset.Subset.refl _) known.state)) hz.prod
    have sz : supp z.1 ⊆ B := supports_iff_supp.mp (fun π hπ => congrArg Prod.fst (suppz π hπ))
    rw [Finset.union_eq_left.mpr sz] at k ⊢
    obtain ⟨B', done⟩ := finish sep h hx (hd.trans sub) known.start ho (fits_one_iff.mp fit) .refl
    have grows : B ⊆ B' := reach_names done.reach
    have rel' := moreRel_one k grows
    obtain ⟨_, _, π, fix, eq⟩ := rel'
    exact ⟨_, done.reach, .after (B := B') ⟨sub, k, π, fun a ha => fix a (sub ha), eq⟩⟩
  | after r =>
    obtain ⟨v', hs', r'⟩ := (more_sim hW hE hsem he _).step _ _ _ r hs
    exact ⟨v', .step hs', .after r'⟩

include hW hE hsem in
private theorem reverse_pool (hc : Supports (↑s : Set A) c) (sep : Separates tests) (h : On M sem tests L Sp s c (Tree.ret x) p)
    (hx : Supports (↑s : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q)) :
    PoolLe M sem E D (Cfg.one T t (Tree.ret x) p o) (Cfg.one T t c p o) q := by
  let R := Replay sem E D t x c p o
  have start : R (D, Cfg.one T t (Tree.ret x) p o, q) (D, Cfg.one T t c p o, q) :=
    .before (Finset.Subset.refl _) (hk.known (hx.mono hd)) hf
  have k := hk.known (hc.mono hd)
  have reach : ∀ u v u', R u v → (sys M sem E).Reach u u' →
      ∃ v', (sys M sem E).Reach v v' ∧ R u' v' := by
    intro u v u'
    apply Sys.reach_of
    rintro _ _ _ rel (hs | ⟨_, hm⟩)
    · exact replay_step hW hE hsem hk.env hd ho sep h hx rel hs
    · obtain ⟨_, _, mv, _, rel'⟩ := replay_move hW hE hsem hk.env rel hm
      exact ⟨_, .move mv, rel'⟩
  -- Undo the permutation on the entire run from the original named start.
  have endpoint : ∀ B τ q', (sys M sem E).Reach (D, Cfg.one T t (Tree.ret x) p o, q) (B, τ, q') →
      ∃ B' τ', (sys M sem E).Reach (D, Cfg.one T t c p o, q) (B', τ', q') ∧
        (τ.pool.dom = ∅ → τ' = τ) := by
    intro B τ q' hr
    obtain ⟨_, hr', r⟩ := reach _ _ _ start hr
    cases r with
    | before _ _ _ => exact ⟨_, _, hr', fun e => (Finset.singleton_ne_empty t e).elim⟩
    | after rr =>
      obtain ⟨_, _, π, fix, rfl⟩ := rr
      obtain ⟨_, hr''⟩ := reach_rename hE hsem k fix hr'
      exact ⟨_, _, hr'', fun _ => rfl⟩
  refine ⟨?_, ?_, fun _ hv => (ret_no_div hx hd hk ho hf hv).elim, ?_⟩
  · rintro τ q' ⟨he, B, hr⟩
    obtain ⟨B', τ', run, eq⟩ := endpoint B τ q' hr
    exact ⟨he, B', eq he ▸ run⟩
  · rintro q' ⟨B, τ, hr⟩
    obtain ⟨B', τ', run, _⟩ := endpoint B τ q' hr
    exact ⟨B', τ', run⟩
  · intro hi
    refine Sys.inf_of reach ?_ start hi
    intro _ v _ r hm
    obtain ⟨_, v', mv, mark, rel⟩ := replay_move hW hE hsem hk.env r hm
    exact ⟨v, v', .refl _, mark rfl ▸ mv, rel⟩

include hW hE hsem in
theorem return_rigid (sep : Separates tests) (h : On M sem tests L Sp s c (Tree.ret x) p)
    (hc : Supports (↑s : Set A) c)
    (hx : Supports (↑s : Set A) (Tree.ret x : Tree (thrSigF A F S).R X)) :
    On M sem tests L Sp s (Tree.ret x) c p := by
  refine ⟨h.right, h.left, ?_⟩
  intro E _ D q t T o hd hk ho hf
  exact ⟨reverse_pool hW hE hsem hc sep h hx hd hk ho hf,
    fun _ hp _ obs => (return_no_test hf sep hp obs).elim⟩

include hW hE hsem in
theorem roU_of_safe (hc : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (h : (∃ x : X, NoFault.LeS M sem Sp s c (Tree.ret x) p) ∨ NoFault.LeS M sem Sp s c ⊥ p) :
    Pool.RoU M sem Sp s c p := by
  rcases h with ⟨x, h⟩ | h
  · have hx : M.SafeDRev sem (fun _ => Set.univ) Sp s (Tree.ret x) p :=
      Machine.safeD_retRev h.right.supports (Set.mem_univ _)
    have k := return_rigid hW hE hsem dead_laws.2 h h.left.supports h.right.supports
    exact .inl ⟨x, ⟨hc, hx, h.shows⟩, ⟨hx, hc, k.shows⟩⟩
  · have hb : M.SafeDRev sem (fun _ => Set.univ) Sp s (⊥ : Tree (thrSigF A F S).R X) p :=
      Machine.safeD_botRev _ _ _ _
    exact .inr ⟨⟨hc, hb, h.shows⟩, ⟨hb, hc, (bot_rigid dead_laws.2 h).shows⟩⟩

end SSA.Refinement.NoFault.Proofs
