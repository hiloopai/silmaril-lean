module

public import Silmaril.SSA.PoolTraces.Names.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms

/-! A limit to literal trace comparison in Krishnaswami's concurrent model.
The separating sequence takes a result and uses every positive atom. -/

namespace SSA.Pool.PoolTraces.Names.Proofs

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg
attribute [local instance] partAlg

variable {S : ActSig.{0}} [∀ k, Nominal ℕ (S.Arg k)] [∀ k, Nominal ℕ (S.Ret k)]
  {W : Type} [NomSepAlg ℕ W] {M : Machine ℕ S W}

private theorem prec : Precise (emptyPred W) .unit :=
  fun _ _ _ h₁ h₂ _ _ => h₁.trans h₂.symm

public theorem named : (supply W false).Named {0} where
  part π _ q := by
    cases q with
    | start | between => exact (NomSepAlg.smul_emp π).symm
    | live n a => exact (smul_cell π a (LCell.full false PUnit.unit)).symm
  move π hp _ _ _ _ _ _ h := by
    cases h with
    | take =>
      simp only [MvLbl.smul_cont, NomSepAlg.smul_emp, hp 0 (Finset.mem_singleton_self _), Finset.map_empty]
      exact .take
    | make n a _ =>
      simp only [MvLbl.smul_node, Lbl.smul_newlock, NomSepAlg.smul_emp, Finset.map_singleton]
      exact .make n (π a) Bool.noConfusion
    | free n a =>
      simp only [MvLbl.smul_node, Lbl.smul_destroy, NomSepAlg.smul_emp, Finset.map_empty]
      exact .free n (π a)
  known _ _ _ _ _ _ h := by cases h <;> exact subset_rfl
  fresh _ _ _ _ _ _ h := by cases h <;> exact subset_rfl
  made s _ _ _ _ _ _ hd hs h := by
    cases h with
    | take =>
      refine ⟨fun _ _ => rfl, fun π hp => ?_⟩
      have he := hp 0 (Finset.mem_union_left _ (Finset.mem_union_left _ (hd (Finset.mem_singleton_self _))))
      simp only [MvLbl.smul_cont, NomSepAlg.smul_emp, he]
      rfl
    | make n a _ =>
      constructor
      · intro π hp
        exact congrArg (Position.live (n + 1)) (hp a (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
      · intro π hp
        have he := hp a (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
        simp only [MvLbl.smul_node, Lbl.smul_newlock, NomSepAlg.smul_emp, he]
    | free n a =>
      refine ⟨fun _ _ => rfl, fun π hp => ?_⟩
      have hq := hs π (fun b hb => hp b (Finset.mem_union_left _ (Finset.mem_union_left _ hb)))
      have he : π a = a := (Position.live.inj hq).2
      rw [MvLbl.smul_node, Lbl.smul_destroy, NomSepAlg.smul_emp, he]

private theorem plainSafe {D : Finset ℕ} {p : Part ℕ W PUnit} :
    M.SafeD (emptyPred W) (fun _ => Set.univ) (fun _ => ∅) D (plain S) p :=
  Machine.safeD_ret (fun π _ => Tree.smul_ret π PUnit.unit) trivial

private theorem renDestroy (π : FinPerm ℕ) (a : ℕ) :
    π • destroyN a (plain S) = destroyN (π a) (plain S) := by
  unfold destroyN plain
  rw [Tree.smul_node_mk (S := thrSigF ℕ PUnit S) π (.inr .destroy) a]
  simp only [Tree.smul_ret]
  rfl

public theorem equivalent (hw : NomSepAlg.W1 ℕ W) (he : M.Equivariant) :
    Pool.Equiv M (emptyPred W) {0} (reserve S) (plain S) emp := by
  apply EquivS.newlock_destroy hw he (fun π _ p hp => by
    obtain rfl : p = emp := hp
    exact NomSepAlg.smul_emp π) _ plainSafe
  have hs : Supports (↑({0} : Finset ℕ) : Set ℕ) (reserve S) :=
    supports_node_fun (fun _ _ => rfl) (fun π _ a => renDestroy π a) subset_rfl
  refine Machine.safeD_newlock hs prec rfl (join_emp _) ?_
  intro a _ p' hj
  refine Machine.safeD_destroy ?_ hj (fun _ _ _ _ => plainSafe)
  intro π hp
  rw [renDestroy, hp a (Finset.mem_insert_self _ _)]

public theorem admissible {q q' B N l b} (h : Link W true q B N l b q') :
    Link W false q B N l b q' := by
  cases h with
  | take => exact .take
  | make n a _ => exact .make n a Bool.noConfusion
  | free n a => exact .free n a

public theorem unique {q q' q'' B N l b B' N' l' b'}
    (h : Link W true q B N l b q') (h' : Link W true q B' N' l' b' q'') :
    B = B' ∧ N = N' ∧ l = l' ∧ b = b' ∧ q' = q'' := by
  cases h with
  | take | free => cases h'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | make n a ha =>
    cases h' with
    | make _ a' ha' =>
      obtain rfl := ha rfl
      obtain rfl := ha' rfl
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

public theorem start : Start (supply W false) {0} Tbl.nil 0 emp none .start :=
  ⟨named, Finset.mem_singleton_self _, Tbl.supports_nil, by simp [supp_emp],
    (fun _ h => by cases h), fun _ _ => rfl⟩

public theorem not_named : ¬ (supply W true).Named {0} := by
  intro hn
  let π := FinPerm.swap 1 2
  have hp : ∀ a ∈ ({0} : Finset ℕ), π a = a := by
    intro a ha
    obtain rfl := Finset.mem_singleton.1 ha
    exact FinPerm.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hm := Link.make (W := W) (fixed := true) 0 1 (fun _ => rfl)
  have hh := hn.move π hp _ _ _ _ _ _ hm
  have he : 1 = π 1 := (Position.live.inj (unique hm hh).2.2.2.2).2
  simp [π] at he

private abbrev system (M : Machine ℕ S W) := sys M (emptyPred W) (supply W true)
private abbrev St (S : ActSig.{0}) (W : Type) := Finset ℕ × Cfg ℕ S W PUnit PUnit × Position

private def rank : Position → ℕ
  | .start => 0
  | .between n | .live n _ => n

variable {u v : St S W} {k : ℕ}

omit [∀ k, Nominal ℕ (S.Arg k)]

/-- A previously allocated atom is a strict upper bound for later marks. -/
private theorem boundMove {b : Bool} (h : (system M).move u b v)
    (hk : k ∈ u.1) (hr : rank u.2.2 < k) :
    rank u.2.2 ≤ rank v.2.2 ∧ rank v.2.2 < k ∧ (b = true → rank u.2.2 < rank v.2.2) := by
  cases h with
  | mk _ he _ _ hd =>
    cases he with
    | take | free => exact ⟨le_rfl, hr, Bool.noConfusion⟩
    | make n a ha =>
      obtain rfl := ha rfl
      have hn : n + 1 ≠ k := fun hh =>
        Finset.disjoint_left.1 hd (Finset.mem_singleton.2 hh.symm) (Finset.mem_union_left _ hk)
      change n < k at hr
      exact ⟨Nat.le_succ _, show n + 1 < k by omega, fun _ => Nat.lt_succ_self _⟩

private theorem boundReach (h : (system M).Reach u v)
    (hk : k ∈ u.1) (hr : rank u.2.2 < k) :
    rank u.2.2 ≤ rank v.2.2 ∧ rank v.2.2 < k := by
  induction h with
  | refl => exact ⟨le_rfl, hr⟩
  | tail h ht ih =>
    rcases ht with hs | ⟨_, hm⟩
    · cases hs; exact ih
    · obtain ⟨hm, hn, _⟩ := boundMove hm (reach_names h hk) ih.2
      exact ⟨ih.1.trans hm, hn⟩

private theorem blocked (hk : k ∈ u.1) (hr : rank u.2.2 < k) : ¬ (system M).Inf u := by
  intro h
  generalize he : k - rank u.2.2 = n
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    obtain ⟨s, t, hst, hm, hnext⟩ := h.unfold
    obtain ⟨h₁, h₂⟩ := boundReach hst hk hr
    obtain ⟨_, h₃, h₄⟩ := boundMove hm (reach_names hst hk) h₂
    have h₅ := h₄ rfl
    exact ih (k - rank t.2.2) (by omega)
      (reach_names (hst.trans (.move hm)) hk) h₃ hnext rfl

private noncomputable abbrev initial (S : ActSig.{0}) (W : Type) [NomSepAlg ℕ W] : St S W :=
  ({0}, Cfg.one Tbl.nil 0 (reserve S) emp none, .start)

private theorem noMove {b} (h : (system M).move (initial S W) b v) : False := by
  cases h with
  | mk _ he hv _ _ =>
    cases he
    have := hv.cont_out
    cases this

private theorem firstStep (h : (system M).step (initial S W) v) : ¬ (system M).Inf v := by
  cases h with
  | @mk _ _ _ _ t B N z _ hs hd =>
    have he : t = 0 := Finset.mem_singleton.1 hs.mem_pool
    subst t
    obtain ⟨a, _, _, _, rfl, rfl, _, _⟩ := hs.newlock_inv (FMap.val_single_self _ _)
    have hn : a ≠ 0 := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self a)
      (Finset.mem_union_left _ (Finset.mem_singleton.2 h))
    exact blocked (k := a) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      (Nat.pos_of_ne_zero hn)

public theorem reserve_fails :
    ¬ Infs M (emptyPred W) (supply W true) {0} (Cfg.one Tbl.nil 0 (reserve S) emp none) .start := by
  intro hi
  obtain ⟨s, t, hr, hm, ht⟩ := hi.unfold
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨v, he, hv⟩
  · exact noMove hm
  rcases he with hs | ⟨_, hb⟩
  · exact firstStep hs (Sys.Inf.of_reach hv (Sys.Inf.of_move hm ht))
  · exact noMove hb

private abbrev blank (S : ActSig.{0}) (T : Tbl ℕ W PUnit) : Cfg ℕ S W PUnit PUnit :=
  ⟨T, FMap.empty, FMap.empty, FMap.empty, emp⟩

private abbrev owns (W : Type) [NomSepAlg ℕ W] (a : ℕ) : Part ℕ W PUnit :=
  cell W a (LCell.full false .unit)

private abbrev table (W : Type) [NomSepAlg ℕ W] (a : ℕ) : Tbl ℕ W PUnit :=
  Tbl.nil.lkIns a (.unit, .free emp)

omit [∀ k, Nominal ℕ (S.Ret k)] in
public theorem initialFit (c : Tree (thrSigF ℕ PUnit S).R PUnit) :
    FitsAt (emptyPred W) (Cfg.one Tbl.nil 0 c emp none) emp emp :=
  fitsAt_closed (t₀ := 0) (c := c) (join_emp emp)

omit [∀ k, Nominal ℕ (S.Ret k)] in
private theorem vacant : FitsAt (emptyPred W) (blank S Tbl.nil) emp emp := by
  have hf := initialFit (W := W) (plain S)
  refine ⟨?_, hf.agree, hf.good, Finset.disjoint_empty_right _⟩
  have hs : (blank S (Tbl.nil : Tbl ℕ W PUnit)).slots = insert .rest {.env} := by
    simp [Cfg.slots, Tbl.nil]
  rw [hs]
  exact BigJoin.insert (i := Slot.rest) (by simp) (BigJoin.singleton _ Slot.env) (join_emp _)

omit [∀ k, Nominal ℕ (S.Ret k)] in
private theorem occupied (a : ℕ) :
    FitsAt (emptyPred W) (blank S (table W a)) (owns W a) (owns W a) := by
  have hf := vacant (W := W) (S := S)
  have hg := hf.good.lkIns a (PUnit.unit, .free emp) prec (fun _ e => (LockE.free.inj e).symm)
  have heq : (FMap.empty : FMap ℕ (LCell PUnit)).insert a (LCell.full false .unit) =
      FMap.single a (LCell.full false .unit) := FMap.ext_val rfl
  have hag := hf.agree.lkIns a PUnit.unit (.free emp)
  change (table W a).Agree (emp, FMap.empty, FMap.empty.insert a (LCell.full false .unit), FMap.empty) at hag
  rw [heq] at hag
  refine ⟨?_, hag, hg, Finset.disjoint_empty_right _⟩
  let σ := blank S (table W a)
  have hs : σ.slots = insert .rest (insert .env {.lock a}) := by
    simp [σ, Cfg.slots, table, Tbl.lkIns, Tbl.nil]
  have h1 := BigJoin.singleton (σ.part (owns W a)) (.lock a)
  have hp : σ.part (owns W a) (.lock a) = emp := by simp [Cfg.part, σ, table, Tbl.lkIns, LockE.part]
  rw [hp] at h1
  change BigJoin (σ.part _) σ.slots _
  rw [hs]
  have h2 := BigJoin.insert (i := Slot.env) (by simp) h1 (join_emp (owns W a))
  exact BigJoin.insert (i := Slot.rest) (by simp) h2 (join_comm (join_emp _))

private abbrev before (S : ActSig.{0}) (W : Type) [NomSepAlg ℕ W] (n : ℕ) : St S W :=
  (Finset.range (n + 1), blank S Tbl.nil, .between n)

private abbrev after (S : ActSig.{0}) (W : Type) [NomSepAlg ℕ W] (n : ℕ) : St S W :=
  (Finset.range (n + 1), blank S (table W n), .live n n)

private theorem make (n : ℕ) : (system M).move (before S W n) true (after S W (n + 1)) := by
  have ha : Move (emptyPred W) (blank S Tbl.nil) emp (.node (.newlock (n + 1) .unit emp))
      (blank S (table W (n + 1))) (owns W (n + 1)) :=
    .node (.node trivial (TAct.newlock _ _ _ prec rfl rfl (join_emp emp) (join_comm (join_emp _))))
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩)
  have fresh : Disjoint {n + 1} (Finset.range (n + 1) ∪ supp (emp : W)) := by simp [supp_emp]
  have he : Finset.range (n + 1) ∪ {n + 1} ∪ supp (emp : W) = Finset.range (n + 1 + 1) := by
    rw [supp_emp, Finset.union_empty, Finset.union_singleton, ← Finset.range_add_one]
  unfold after
  rw [← he]
  exact EMove.mk (part := (supply W true).part) (q := .between n) (q' := .live (n + 1) (n + 1))
    vacant (Link.make n (n + 1) (fun _ => rfl)) ha ⟨_, occupied _⟩ fresh

private theorem free (n : ℕ) : (system M).move (after S W n) false (before S W n) := by
  have act : TAct (emptyPred W) (table W n) (owns W n) (.destroy n emp) Tbl.nil emp := by
    have ht := TAct.destroy (sem := emptyPred W) (T := table W n)
      n PUnit.unit emp (join_comm (join_emp (owns W n))) (FMap.val_insert_self _ _ _) (join_emp emp)
    rw [show (table W n).lkDel n = Tbl.nil from Tbl.lkDel_lkIns (T := Tbl.nil) rfl _] at ht
    exact ht
  have ha : Move (emptyPred W) (blank S (table W n)) (owns W n) (.node (.destroy n emp))
      (blank S Tbl.nil) emp := .node (.node trivial act) (Finset.disjoint_empty_left _)
  have he : Finset.range (n + 1) ∪ ∅ ∪ supp (emp : W) = Finset.range (n + 1) := by
    rw [supp_emp, Finset.union_empty, Finset.union_empty]
  unfold before
  rw [← he]
  exact EMove.mk (part := (supply W true).part) (q := .live n n) (q' := .between n)
    (occupied n) (Link.free n n) ha ⟨_, vacant⟩ (Finset.disjoint_empty_left _)

private theorem unbounded : (system M).Inf (before S W 0) := by
  refine Sys.Inf.of_move (make 0) ⟨fun s => ∃ n, s = after S W n, ⟨1, rfl⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨_, _, .move (free n), make n, _, rfl⟩

public theorem plain_covers :
    Infs M (emptyPred W) (supply W true) {0} (Cfg.one Tbl.nil 0 (plain S) emp none) .start := by
  let σ := Cfg.one (Tbl.nil : Tbl ℕ W PUnit) 0 (plain S) emp none
  let τ := (σ.dropThr 0).putOut 0 PUnit.unit emp
  have hr : Step M (emptyPred W) σ emp 0 ∅ ∅ τ := .ret (FMap.val_single_self _ _)
  have hf := initialFit (W := W) (plain S)
  have hd : ({0} : Finset ℕ) ∪ ∅ ∪ supp (emp : W) = {0} := by simp [supp_emp]
  have hstep : (system M).step ({0}, σ, .start) ({0}, τ, .start) := by
    have e := EStep.mk (part := (supply W true).part) (q := .start) (D := {0}) hf hr
      (Finset.disjoint_empty_left _)
    change (system M).step _ ({0} ∪ ∅ ∪ supp (emp : W), τ, .start) at e
    rwa [hd] at e
  obtain ⟨z, hz, hze⟩ := hr.fitsAt_fst hf (fun k v κ p he => by
    rw [show σ.pool.val 0 = some (plain S, emp) from FMap.val_single_self _ _] at he
    exact Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj he)).1)
  have heq : (τ.dropOut 0).dropTok 0 = blank S Tbl.nil := by
    unfold τ σ Cfg.one Cfg.dropOut Cfg.dropTok Cfg.putOut Cfg.dropThr blank tokOne
    congr 1 <;> apply FMap.ext_val <;> funext i <;>
      by_cases e : i = 0 <;> simp [e]
  have hv : Move (emptyPred W) τ emp (.cont 0 .unit emp none) (blank S Tbl.nil) emp := by
    rw [← heq]
    exact .cont (FMap.val_insert_self _ _ _) (join_emp emp) (join_emp emp)
  have hmove : (system M).move ({0}, τ, .start) false (before S W 0) := by
    have hh : {0} ∪ ∅ ∪ supp z.1 = Finset.range 1 := by
      change z.1 = (emp : W) at hze
      rw [hze, hd, Finset.range_one]
    unfold before
    rw [← hh]
    exact EMove.mk (part := (supply W true).part) (q := .start) (q' := .between 0) hz
      Link.take hv ⟨_, vacant⟩ (Finset.disjoint_empty_left _)
  exact Sys.Inf.of_reach ((Sys.Reach.step hstep).trans (.move hmove)) unbounded

end SSA.Pool.PoolTraces.Names.Proofs
