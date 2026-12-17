module

public import Silmaril.SSA.CASChoice.Context.Defs
import Silmaril.Proofs.SSA.CASChoice.Denotation
import Silmaril.Proofs.SSA.CASChoice.Toss

public section
namespace SSA.CASChoice.Proofs

open Nom SepAlg RAV CASWinners Designated.Ref
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]
    {m n : Mem A} {V U : RA.View A} {B : Finset A} {b : Bit}
    {c d : St A (Atomic.asig A) Bit × Views A} {t : Flip.Program A Bit}

theorem publish_den (r : Closed A) (h : Tree.forget (r.den .unit) = embed t) :
    plugged r = St.init (embed (Tree.bind t keep)) := by
  unfold plugged publish
  refine congrArg St.init ((Tree.forget_bind _ _).trans ?_)
  refine Eq.trans ?_ (Tree.mapSig_bind _ _ t keep).symm
  refine congrArg₂ Tree.bind h (funext ?_)
  intro x
  simp only [CTm.den]
  refine actionEq (tested A) (.inl .alloc) ?_ ?_
  · exact ((tested A).interp.val_lg _ _).trans (tested_eval ..)
  intro _
  simp only [Tm.lg, Tm.ren, Interpretation.val]
  exact result (A := A) x

omit [Infinite A] in
private theorem keep_equiv (π : FinPerm A) (x : Bit) : π • keep (A := A) x = keep (π • x) := by
  unfold keep
  rw [Tree.smul_node]
  exact congrArg (Tree.node _) (funext fun _ => Tree.smul_ret π x)

omit [Infinite A] in
private theorem keep_support (x : Bit) : HasSupp (keep (A := A) x) :=
  ⟨∅, fun π _ => by rw [keep_equiv]; cases x <;> rfl⟩

omit [Infinite A] in
private theorem support_bind (hs : HasSupp t) : HasSupp (Tree.bind t keep) :=
  ⟨hs.choose, fun π fix => by
    rw [Tree.smul_bind, hs.choose_spec π fix]
    simp only [keep_equiv, smul_inv_smul]⟩

private theorem prefix_exit (reach : RPoolReaches (Atomic.mach A) c m d n)
    {p : Mem A} (run : RPoolExits (Atomic.mach A) d n B b p) :
    ∃ C, RPoolExits (Atomic.mach A) c m C b p := by
  induction reach with
  | refl => exact ⟨B, run⟩
  | step hs _ ih => obtain ⟨_, tail⟩ := ih run; exact ⟨_, .step hs tail⟩

-- Allocate from main with the other threads already ended.
private theorem after {σ : St A (Atomic.asig A) Bit} {vs : Views A}
    (done : σ.Done b) (e : vs.view Thr.main = U) :
    ∃ j ∉ supp (𝔸 := A) U, ∃ C, RPoolExits (Atomic.mach A) (σ.setTree Thr.main (keep b), vs) m C b
      (wr m j 1 Nat.zero_lt_one (.num 0) U) := by
  subst U
  let τ := σ.setTree Thr.main (keep b)
  let W := vs.view Thr.main
  obtain ⟨j, fresh⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) τ ∪ supp vs ∪ supp m)
  simp only [Finset.mem_union, not_or] at fresh
  have hW : j ∉ supp (𝔸 := A) W := fun h => fresh.1.2 (Views.supp_view_subset vs _ h)
  let n := wr m j 1 Nat.zero_lt_one (.num 0) W
  have alloc : (Atomic.mach A).ActStep ⟨.inl .alloc, (.num 0, W)⟩ m {j} (j, W.set j 1) n := by
    refine ⟨_, RAV.step_alloc _ W m, ⟨j, 1, Nat.zero_lt_one, fresh.2, ?_, hW, rfl⟩,
      ?_, Finset.disjoint_singleton_left.mpr fresh.2⟩
    · rw [Val.supp_num]; simp
    · change {j} ⊆ supp (𝔸 := A) ((j, W.set j 1), n)
      rw [supp_prod, supp_prod, supp_name]
      exact Finset.subset_union_left.trans Finset.subset_union_left
  have here := St.tree_setTree_self σ.main_mem_threads (keep_support (A := A) b)
  have step := RPoolStep.base (𝒱 := vs) here alloc
    (Finset.disjoint_singleton_left.mpr fresh.1.1) (Finset.disjoint_singleton_left.mpr fresh.1.2)
  have finish : (τ.setTree Thr.main (Tree.ret b)).Done b :=
    ⟨Option.some.inj (St.tree_setTree_self τ.main_mem_threads (Tree.finSupp_ret b)), done.2⟩
  exact ⟨j, hW, _, .step step (.done finish)⟩

private theorem cas_published (hs : HasSupp (Flip.program (A := A) isOne)) (b : Bit) :
    ∃ (U : RA.View A) (l j : A) (C : Finset A), 0 < U.ts l ∧ l ≠ j ∧
      RPoolExits (Atomic.mach A) (St.init (Tree.bind (Flip.program isOne) keep), Views.init RA.View.zero)
        emp C b (wr emp j 1 Nat.zero_lt_one (.num 0) U) := by
  obtain ⟨_, U, run⟩ := CASChoice.cas_possible (A := A) RA.View.zero emp b
  obtain ⟨_, _, _, _, l, _, t, ht, eq⟩ := cas_clean run
  have pos : 0 < U.ts l := by rw [eq, RA.View.set_ts_self]; exact ht
  obtain ⟨σ, vs, done, endV, reach⟩ := Flip.continue_reaches keep keep_equiv hs (CASChoice.cas_run.1 run)
  obtain ⟨j, new, _, exit⟩ := after (m := emp) done endV
  have ne : l ≠ j := fun e => new (e ▸ RA.View.mem_supp.2 pos.ne')
  obtain ⟨C, exit⟩ := prefix_exit reach exit
  exact ⟨U, l, j, C, pos, ne, exit⟩

omit [Infinite A] [DecidableEq A] in
private theorem flip_keep : Tree.bind (toss (A := A) id) keep = flipping keep := by
  unfold toss flipping
  rw [Tree.bind_node]
  exact congrArg (Tree.node _) (funext fun b => Tree.ret_bind b keep)

private theorem alloc_step
    (hs : RPoolStep (Atomic.mach A) (St.init (keep b), Views.init V) m B d n) :
    ∃ j t ht, d = (St.init (Tree.ret b), Views.init (V.set j t)) ∧ n = wr m j t ht (.num 0) V := by
  cases hs
  all_goals
    obtain ⟨rfl, eq⟩ := main_only (keep_support b) ‹(St.init _).tree _ = _›
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  rename_i arg κ j _ act
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
  obtain ⟨_, op, mem, sub, _⟩ := act
  obtain ⟨_, _, _, _, t, ht, rfl, rfl⟩ := RAV.alloc_mem op mem sub
  exact ⟨j, t, ht, rfl, rfl⟩

private theorem flip_safe (hs : HasSupp (flipping (A := A) keep)) :
    ¬ RPoolFaults (Atomic.mach A) (St.init (flipping keep), Views.init V) m := by
  rintro ⟨_, _, reach, fault⟩
  cases reach with
  | refl => exact action_no_fault hs ((RAV.step_flip PUnit.unit V m).trans_ne (Option.some_ne_none _)) fault
  | step s tail =>
    obtain ⟨d, _, rfl, _⟩ := flip_step hs s
    cases tail with
    | refl => exact action_no_fault (keep_support d) ((RAV.step_alloc ..).trans_ne (Option.some_ne_none _)) fault
    | step a tail =>
      obtain ⟨_, _, _, rfl, _⟩ := alloc_step a
      cases tail with
      | refl => exact ret_no_fault fault
      | step s _ => exact ret_no_step s

private theorem flip_published (hs : HasSupp (flipping (A := A) keep))
    (run : RPoolExits (Atomic.mach A) (St.init (flipping keep), Views.init V) m B b n) :
    ∃ j t ht, n = wr m j t ht (.num 0) V := by
  cases run with
  | done hd => exact (Tree.ret_ne_node _ _ _ (main_only hs (St.done_iff.1 hd).1).2).elim
  | step s tail =>
    obtain ⟨d, _, rfl, rfl⟩ := flip_step hs s
    cases tail with
    | done hd => exact (Tree.ret_ne_node _ _ _ (main_only (keep_support d) (St.done_iff.1 hd).1).2).elim
    | step a tail =>
      obtain ⟨j, t, ht, rfl, rfl⟩ := alloc_step a
      cases tail with
      | done _ => exact ⟨j, t, ht, rfl⟩
      | step s _ => exact (ret_no_step s).elim

-- A permutation cannot turn a publication mentioning only its own
-- address into one also carrying a timestamp at a distinct address.
private theorem distinct {j l i : A} {d : Bit} {C : Finset A} {t : ℕ} {ht : 0 < t}
    (pos : 0 < U.ts l) (ne : l ≠ j) :
    Res.mk C (d, wr emp i t ht (.num 0) RA.View.zero) ≠
      Res.mk B (b, wr emp j 1 Nat.zero_lt_one (.num 0) U) := by
  intro eq
  obtain ⟨π, img, _⟩ := Res.mk_eq_mk.1 eq
  have same := congrArg Prod.snd img
  change π • wr emp i t ht (.num 0) RA.View.zero = wr emp j 1 Nat.zero_lt_one (.num 0) U at same
  rw [smul_wr, NomSepAlg.smul_emp, RA.View.smul_zero] at same
  have loc := congrArg (fun m : Mem A => m.val j) same
  simp only [wr, FMap.val_insert_self] at loc
  by_cases e : j = π i
  · rw [← e, FMap.val_insert_self] at loc
    have hist := congrArg Excl.val (Option.some.inj loc)
    have stamp := congrArg (fun h : Hist A => h.lastVw.ts l) hist
    simp only [Hist.lastVw_one, RA.View.set_ts_ne _ _ ne] at stamp
    exact pos.ne' stamp.symm
  · rw [FMap.val_insert_of_ne _ e] at loc
    cases loc

omit [Infinite A] in
private theorem supported_flip : HasSupp (Tree.bind (toss (A := A) id) keep) :=
  support_bind (toss_supported (fun _ b => by cases b <;> rfl))

theorem publish_unmatched (b : Bit) :
    ∃ B n, RPoolExits (machine A) (plugged (flipCas (A := A)), Views.init RA.View.zero) emp B b n ∧
      ∀ C d k, RPoolExits (machine A) (plugged (primitive (tested A)), Views.init RA.View.zero) emp C d k →
        Res.mk B (b, n) ≠ Res.mk C (d, k) := by
  have cas := Flip.supported (A := A) (out := isOne) fun π w => ((tested A).equiv none π w).symm
  rw [publish_den _ flipCas_den, publish_den _ (primitive_den _)]
  obtain ⟨U, l, j, B, pos, ne, run⟩ := cas_published cas b
  refine ⟨B, _, ((related (support_bind cas)).exits_iff ghostIncl_inj Atomic.machW_restrict_ghostIncl).2 run, ?_⟩
  intro C d k exit
  have other := ((related supported_flip).exits_iff ghostIncl_inj Atomic.machW_restrict_ghostIncl).1 exit
  rw [flip_keep] at other
  obtain ⟨i, t, ht, rfl⟩ := flip_published (flip_keep ▸ supported_flip) other
  exact Ne.symm (distinct pos ne)

theorem publish_ne :
    outR (machine A) (plugged (flipCas (A := A)), Views.init RA.View.zero) emp ≠
      outR (machine A) (plugged (primitive (tested A)), Views.init RA.View.zero) emp := by
  have safe : ¬ RPoolFaults (machine A) (plugged (primitive (tested A)), Views.init RA.View.zero) emp := by
    rw [publish_den _ (primitive_den _),
        (related supported_flip).faults_iff ghostIncl_inj Atomic.machW_restrict_ghostIncl, flip_keep]
    exact flip_safe (flip_keep ▸ supported_flip)
  unfold outR
  rw [ite_eq_right safe]
  split
  · exact Ne.symm (Option.some_ne_none _)
  intro eq
  obtain ⟨B, n, run, unmatched⟩ := publish_unmatched (A := A) (.inl .unit)
  have same := Set.ext_iff.1 (Option.some.inj eq) (some (Res.mk B ((.inl .unit : Bit), n)))
  obtain ⟨C, d, k, other, obs⟩ | ⟨_, bad⟩ := same.1 (.inl ⟨_, _, _, run, rfl⟩)
  · exact unmatched _ _ _ other (Option.some.inj obs)
  · cases bad

end SSA.CASChoice.Proofs
