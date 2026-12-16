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
end SSA.Pool.PoolTraces.Names.Proofs
