module

public import Silmaril.SSA.Refinement.JointPosts.Defs
public import Silmaril.SSA.Refinement.IndexedPosts.Thms
public import Silmaril.SSA.Refinement.NoFault.Thms
public import Silmaril.SSA.Refinement.NaturalOrder.Transfer

/-! Independent extension of the fork–join simulation of Neel Krishnaswami,
*ssa-v2*. A base-only inline pool lets us rule out a wait in each phase. -/

public section
namespace SSA.Refinement.JointPosts.Proofs

universe u

section General
open Nom SepAlg Pool Machine LocalOutcomes Observations
open scoped ProdAlg

variable {A W F X Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {t : A} {p : Part A W F} {w : W}
  {c : Tree (thrSigF A F S).R X} {E : Pool.Env A W F X}

private def Plain (M : Machine A S W) (σ : Cfg A S W F X) : Prop :=
  ∀ t c p, σ.pool.val t = some (c, p) → Acts (BaseI0 M F) c

private theorem plain_one {T : Tbl A W F} {o : Option F}
    (hc : Acts (BaseI0 M F) c) : Plain M (Cfg.one T t c p o) := by
  intro i x y ht
  have : i = t := Finset.mem_singleton.mp (FMap.mem_dom_iff.mpr ⟨_, ht⟩)
  subst i
  have e := (FMap.val_single_self t (c, p)).symm.trans ht
  cases Option.some.inj e
  exact hc

private theorem plain_step {g : Part A W F} {B N : Finset A}
    (h : Plain M σ) (st : Pool.Step M sem σ g t B N τ) : Plain M τ := by
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp st.mem_pool
  have hc := h _ _ _ ht
  intro i y r hy
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact (st.ne_bot ht rfl).elim
  · obtain ⟨_, _, rfl⟩ := st.ret_inv ht
    change (σ.pool.erase t).val i = _ at hy
    by_cases he : i = t
    · subst i
      simp only [FMap.val_erase_self, reduceCtorEq] at hy
    · rw [FMap.val_erase_of_ne _ he] at hy
      exact h _ _ _ hy
  · obtain ⟨⟨k, v, rfl, _⟩, hk⟩ := hc.node
    obtain ⟨_, _, b, _, h', _, _, _, _, _, rfl⟩ := st.base_inv ht
    change (σ.pool.insert t (κ b, (h', p.2))).val i = _ at hy
    by_cases he : i = t
    · subst i
      rw [FMap.val_insert_self] at hy
      cases Option.some.inj hy
      exact hk b
    · rw [FMap.val_insert_of_ne _ he] at hy
      exact h _ _ _ hy

private theorem plain_reach {v v' : Finset A × Cfg A S W F X × E.Q}
    (h : Plain M v.2.1) (hr : (sys M sem E).Reach v v') : Plain M v'.2.1 := by
  induction hr with
  | refl => exact h
  | tail _ tr ih =>
    rcases tr with hs | ⟨_, hm⟩
    · cases hs with
      | mk _ st _ => exact plain_step ih st
    · cases hm with
      | mk _ _ mv _ _ =>
        intro i y r hy
        rw [mv.pool_eq] at hy
        exact ih _ _ _ hy

omit [Nominal A F] in
private theorem not_wait (hc : Acts (BaseI0 M F) c) : ¬ Waits M σ w c := by
  rintro ⟨_, _, rfl, hw⟩
  obtain ⟨k, v, rfl, hi⟩ := hc.node.1
  exact hi _ hw

omit [Nominal A F] in
private theorem plain_live (h : Plain M σ) (hl : σ.pool.dom ≠ ∅)
    (hw : ∀ i y r, σ.pool.val i = some (y, r) → Waits M σ w y) : False := by
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hl
  obtain ⟨⟨x, r⟩, hv⟩ := FMap.mem_dom_iff.mp ht
  exact not_wait (h _ _ _ hv) (hw _ _ _ hv)

variable {κs : (thrSigF A F S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF A F S).R X}
  {y : Tree (thrSigF A F S).R Z} {r : Tree (thrSigF A F S).R X}

omit [Nominal A F] in
private theorem child_not_wait (hy : Acts (BaseI0 M F) (y.bind fun _ => r)) :
    ¬ Waits M σ w (y.bind fun _ => stopN κs) := by
  rcases Tree.cases y with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.bot_bind]
    rintro ⟨a, k, eq, _⟩
    exact Tree.bot_ne_node a k eq
  · rw [Tree.ret_bind]
    exact fun hw => waits_node.mp hw
  · rw [Tree.bind_node] at hy ⊢
    obtain ⟨k, v, rfl, hi⟩ := hy.node.1
    exact fun hw => hi _ (waits_node.mp hw)

variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {Sp : Finset A → Set (Part A W F)} {D : Finset A} {P Q : F}
  {c' : Tree (thrSigF A F S).R X}

private theorem fork_live {n : ℕ} {u v : Finset A × Cfg A S W F X × E.Q}
    (h : FJRel M sem E t P Q κs y r p n u v) (hp : Plain M v.2.1)
    (hq : ∃ b ∈ sem Q, b ≠ emp) (hl : u.2.1.pool.dom ≠ ∅)
    (hw : ∀ i x b, u.2.1.pool.val i = some (x, b) → Waits M u.2.1 w x) : False := by
  cases h with
  | start _ _ => exact waits_node.mp (hw _ _ _ (FMap.val_single_self ..))
  | mid _ _ hm _ _ =>
    exact child_not_wait (hp _ _ _ hm.thr_s) (hw _ _ _ hm.thr_a)
  | ahead _ _ ha =>
    cases ha with
    | done _ he =>
      rw [he] at hp
      exact plain_live hp hl hw
    | mid _ _ hm =>
      obtain ⟨_, running⟩ := waits_node.mp (hw _ _ _ hm.1)
      cases hm.2.2.1 with
      | stopped _ stopped =>
        rw [stopped] at running
        cases running
      | running _ he _ =>
        obtain ⟨b, hb, hn⟩ := hq
        exact hn (he b hb)

/-- Only the source pool matters. At a dead non-bottom state all its
live threads would be waiting, which fails on a base-only run. -/
theorem order_of_base (hc : Acts (BaseI0 M F) c) (h : LeSRev M sem Sp D c c' p) :
    Order M sem {dead} Sp D c c' p := by
  refine ⟨h, ?_⟩
  rintro E _ K q t T o hd _ hs hf _ rfl q' ⟨K', σ, hr, hl, hb, hn⟩
  have hg := GoodRev.reach hr (good_one_of_safeDRev h.safe hd hs hf)
  obtain ⟨_, fit⟩ := hg.fits
  have hw := ((disabled_iff fit (goodQRev_not_localFault hg) hb).mp hn).1
  exact (plain_live (plain_reach (plain_one hc) hr) hl hw).elim

-- Fit is invariant under both pool steps and observer moves.
omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem fits_reach {u v : Finset A × Cfg A S W F X × E.Q}
    (hf : Fits sem u.2.1 (E.part u.2.2)) (hr : (sys M sem E).Reach u v) :
    Fits sem v.2.1 (E.part v.2.2) := by
  induction hr with
  | refl => exact hf
  | tail _ tr ih =>
    rcases tr with hs | ⟨_, hm⟩
    · cases hs with
      | mk _ step _ => exact step.fits ih
    · cases hm with
      | mk _ _ _ fit _ => exact fit

/-- Transfer each reachable fork–join configuration to the inline pool.
In the middle phase the child can advance whenever all live threads
are off bottom. In the final phase the join entry is stopped. -/
theorem avoids_fork (hc : Tree.ChildStops y)
    (hi : Acts (BaseI0 M F) (y.bind fun _ => r)) (hq : ∃ b ∈ sem Q, b ≠ emp)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (y.bind fun _ => r) p)
    (h : NoFault.Domain M sem Sp D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs y r)) p) :
    NoFault.Avoids M sem {dead} Sp D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs y r)) p := by
  rintro E _ K q t T o hd hk hstop hf _ rfl q' ⟨K', σ, hr, hl, hb, hn⟩
  obtain ⟨_, fit⟩ := fits_reach hf hr
  have nf := h.free E K q t T o hd hk hstop hf _ hr
  have hw := ((disabled_iff fit nf hb).mp hn).1
  have start : FJRel M sem E t P Q κs y r p 3
      (K, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs y r)) p o, q)
      (D, Cfg.one T t (y.bind fun _ => r) p o, q) := .start hd hs
  obtain ⟨v, _, hv, rel⟩ := (fj_isim hc).reach start hr
  exact fork_live rel (plain_reach (plain_one hi) hv) hq hl hw

theorem order_of_fork (hc : Tree.ChildStops y)
    (hi : Acts (BaseI0 M F) (y.bind fun _ => r)) (hq : ∃ b ∈ sem Q, b ≠ emp)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (y.bind fun _ => r) p)
    (h : LeSRev M sem Sp D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs y r)) c' p) :
    Order M sem {dead} Sp D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs y r)) c' p := by
  have ha := avoids_fork hc hi hq hs (NoFault.Domain.of_safe h.safe)
  exact ⟨h, fun E _ K q t T o hd hk ht hf P' he q' he' =>
    (ha E K q t T o hd hk ht hf P' he q' he').elim⟩

theorem independent_iff_transfer {Post : Finset A → Set (X × Part A W F)} (hm : Monotone Post) :
    Outbox.Independent D Post ↔ ∀ K L z, D ⊆ K → D ⊆ L → supp z ⊆ L →
      z ∈ Post K → z ∈ Post L := by
  constructor
  · intro h K L z hk hl hz hp
    apply h (K ∪ supp z) L z (Finset.union_subset_union_left hk) (Finset.union_subset hl hz)
    exact hm Finset.subset_union_left hp
  · intro h K L z hk hl hp
    exact h K L z (Finset.subset_union_left.trans hk) (Finset.subset_union_left.trans hl)
      (Finset.subset_union_right.trans hl) hp

end General

section Standard

open Nom SepAlg Pool Machine Observations Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

private theorem read_i0 : Acts (BaseI0 M (Std.Fml A)) (finish l) := by
  refine Acts.node_intro ⟨_, _, rfl, ?_⟩ (fun _ => Acts.ret _ _)
  intro w e
  obtain ⟨_, h⟩ := Std.read_nonemptyD16 ((Std.mt_stepD16 ..).symm.trans e)
  exact h

-- Specialize the standard owned-read argument of Outbox.N5 to a permissive exit.
private theorem read_safe (hl : l ∈ D) :
    (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (finish l) (part l (.num 0)) := by
  have hs : Supports (↑D : Set A) (finish l) := by
    refine Tree.supports_node_const ?_ (fun π _ => Tree.smul_ret π _)
    intro π hπ
    exact congrArg (fun x => (⟨.inl (.inl Std.SEOpD16.read), x⟩ :
      (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).Act)) (hπ l hl)
  refine safeD_baseRev hs ?_
  intro g w hj
  have e := Heap.join_val hj (Std.single_val_self l (.num 0))
  refine ⟨fun bad => Std.read_ne_none_ofD16 e ((Std.mt_stepD16 ..).symm.trans bad), ?_⟩
  rintro B b w' ⟨_, st, hm, hb, _⟩ _
  obtain ⟨_, _, rfl⟩ := Std.read_memD16 e ((Std.mt_stepD16 ..).symm.trans st) hm hb
  exact ⟨_, hj, safeD_retRev (fun π _ => Tree.smul_ret π _) trivial⟩

private theorem occupied_nonempty : ∃ b ∈ sem (occupied l), b ≠ emp := by
  refine ⟨part l (.num 0), ⟨_, rfl⟩, ?_⟩
  intro eq
  have bad := congrArg (fun p : Resources A => p.1.val l) eq
  change (Heap.single l (.num 0)).val l = none at bad
  rw [Std.single_val_self] at bad
  cases bad

theorem n5 (hl : l ∈ D) :
    Order M sem {dead} (fun _ => ∅) D (wide l) (Tree.ret .unit) (part l (.num 0)) ∧
    Order M sem {dead} (fun _ => ∅) D (Tree.ret .unit) (wide l) (part l (.num 0)) := by
  obtain ⟨h, h'⟩ := observations hl
  refine ⟨?_, order_of_base (Acts.ret _ _) h'⟩
  let c : Code A := Tree.ret .unit
  have eq : wide l = Tree.node ⟨.inr .fork, (occupied l, occupied l)⟩
      (fjK (fun _ => ⊥) c (finish l)) := by
    simp only [wide, program, fjK, c, Tree.ret_bind]
  rw [eq] at h ⊢
  refine order_of_fork (Tree.childStops_ret PUnit.unit) ?_ ?_ ?_ h
  · rw [Tree.ret_bind]
    exact read_i0
  · exact occupied_nonempty
  · rw [Tree.ret_bind]
    exact read_safe hl

open NaturalOrder

private theorem test_i0 : Acts (BaseI0 M (Std.Fml A)) (N6.test l) := by
  refine Acts.node_intro read_i0.node.1 ?_
  intro (x : Val A)
  by_cases hx : x = Val.num 0
  · erw [ite_eq_left hx]
    exact Acts.ret _ _
  · erw [ite_eq_right hx]
    refine Acts.node_intro ⟨_, _, rfl, ?_⟩ (fun _ => read_i0)
    intro w e
    obtain ⟨_, h⟩ := Std.step_nonemptyD16 _ ((Std.mt_stepD16 ..).symm.trans e)
    exact h

theorem n6 (hl : l ∈ D) :
    NoFault.EquivS M sem (fun _ => ∅) D (NaturalOrder.N6.program l) (Tree.ret .unit) (part l (.num 0)) := by
  let c : Code A := Tree.ret .unit
  have eq : N6.program l = Tree.node ⟨.inr .fork, (occupied l, occupied l)⟩
      (fjK (fun _ => ⊥) c (N6.test l)) := by
    simp only [N6.program, N6.transfer, fjK, c, Tree.ret_bind]
  have dom := NoFault.Domain.of_valid (N6.runs hl)
  have inlineSafe := (N6.test_eq hl).1
  have ret := NoFault.Domain.of_safe inlineSafe.safe'
  have ha : NoFault.Avoids M sem {dead} (fun _ => ∅) D (N6.program l) (part l (.num 0)) := by
    rw [eq] at dom ⊢
    refine avoids_fork (Tree.childStops_ret PUnit.unit) ?_ occupied_nonempty ?_ dom
    · rw [Tree.ret_bind]
      exact test_i0
    · rw [Tree.ret_bind]
      exact inlineSafe.safe
  obtain ⟨left, right⟩ := N6.observations hl
  exact ⟨(NoFault.on_iff_of_avoids ha).mpr ⟨dom, ret, left⟩,
    (NoFault.on_iff_of_avoids (NoFault.avoids_ret dead_laws.2)).mpr ⟨ret, dom, right⟩⟩

end Standard
end SSA.Refinement.JointPosts.Proofs
