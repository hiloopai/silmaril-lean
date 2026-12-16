module

public import Silmaril.SSA.MixedSCBounds.Probe.Defs
public import Silmaril.SSA.MixedSCBounds.Refinement.Defs
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV
variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [NomSepAlg 𝔸 W]
  {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {N : Machine 𝔸 (S.withView 𝔸) W}
  {k : S.Kind} {a : S.Arg k} {b : S.Ret k} {V : RA.View 𝔸} {m n : W} {B : Finset 𝔸}

private theorem at_main (k : S.Kind) (a : S.Arg k) :
    (probe 𝔸 S k a).tree Thr.main = some (SSA.Tree.node (R := (thrSig 𝔸 S).R) ⟨.inl k, a⟩ SSA.Tree.ret) := by
  apply St.tree_init_main
  refine ⟨supp (𝔸 := 𝔸) a, fun π h => ?_⟩
  have e : π • a = a := smul_eq_of_fixes_supp h
  erw [SSA.Tree.smul_node_mk, e]
  congr 1
  funext b
  erw [SSA.Tree.smul_ret, smul_inv_smul]

private theorem at_node {i : Thr 𝔸} {t : SSA.Tree (thrSig 𝔸 S).R (S.Ret k)}
    (ht : (probe 𝔸 S k a).tree i = some t) :
    i = Thr.main ∧ t = SSA.Tree.node (R := (thrSig 𝔸 S).R) ⟨.inl k, a⟩ SSA.Tree.ret := by
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  rw [probe, St.threads_init, Finset.mem_singleton] at hi
  subst i
  exact ⟨rfl, Option.some.inj (ht.symm.trans (at_main k a))⟩

private theorem returned (x : X) : (St.init (𝔸 := 𝔸) (S := S) (SSA.Tree.ret x)).Done x :=
  ⟨Option.some.inj (St.tree_init_main (SSA.Tree.finSupp_ret x)), fun _ _ h => by cases h⟩

private theorem not_done (x : S.Ret k) : ¬ (probe 𝔸 S k a).Done x := by
  intro hd
  exact SSA.Tree.ret_ne_node _ _ _ (Option.some.inj ((St.done_iff.mp hd).1.symm.trans (at_main k a)))

omit [Infinite 𝔸] in
private theorem no_node {σ : St 𝔸 S X} {x : X} (hd : σ.Done x) (onlyMain : σ.threads = {Thr.main})
    {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → SSA.Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (SSA.Tree.node a κ)) : False := by
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  rw [onlyMain, Finset.mem_singleton] at hi
  subst i
  exact SSA.Tree.ret_ne_node _ _ _ (Option.some.inj ((St.done_iff.mp hd).1.symm.trans ht))

private theorem sc_first {σ : St 𝔸 S (S.Ret k)} (hs : M.PoolStep (probe 𝔸 S k a) m B σ n) :
    ∃ b, M.ActStep ⟨k, a⟩ m B b n ∧ σ = St.init (SSA.Tree.ret b) := by
  cases hs
  all_goals
    obtain ⟨rfl, eq⟩ := at_node ‹(probe 𝔸 S k a).tree _ = _›
    have kinds := congrArg ActSig.Act.kind (SSA.Tree.node_act_inj eq)
    cases kinds
  obtain ⟨rfl, rfl⟩ := SSA.Tree.node_mk_inj eq
  exact ⟨_, by assumption, rfl⟩

private theorem ra_first {d : St 𝔸 S (S.Ret k) × Views 𝔸}
    (hs : RPoolStep N (probe 𝔸 S k a, Views.init V) m B d n) :
    ∃ b U, N.ActStep ⟨k, (a, V)⟩ m B (b, U) n ∧ d = (St.init (SSA.Tree.ret b), Views.init U) := by
  cases hs
  all_goals
    obtain ⟨rfl, eq⟩ := at_node ‹(probe 𝔸 S k a).tree _ = _›
    have kinds := congrArg ActSig.Act.kind (SSA.Tree.node_act_inj eq)
    cases kinds
  obtain ⟨rfl, rfl⟩ := SSA.Tree.node_mk_inj eq
  exact ⟨_, _, by assumption, rfl⟩

theorem probe_exits (ha : M.ActStep ⟨k, a⟩ m ∅ b n) : M.PoolExits (probe 𝔸 S k a) m ∅ b n := by
  have hs : M.PoolStep (probe 𝔸 S k a) m ∅ (St.init (SSA.Tree.ret b)) n :=
    .base (at_main k a) ha (Finset.disjoint_empty_left _)
  simpa only [Finset.union_empty] using Machine.PoolExits.step hs (.done (returned b))

theorem probe_exit_step (hx : M.PoolExits (probe 𝔸 S k a) m B b n) : M.ActStep ⟨k, a⟩ m B b n := by
  cases hx with
  | done hd => exact (not_done b hd).elim
  | step hs hr =>
    obtain ⟨y, ha, rfl⟩ := sc_first hs
    cases hr with
    | done hd => rw [Finset.union_empty, ← (returned y).unique hd]; exact ha
    | step ht _ =>
      cases ht <;> exact (no_node (returned y) (St.threads_init _) ‹_›).elim

theorem probe_ra_exits {U : RA.View 𝔸} (ha : N.ActStep ⟨k, (a, V)⟩ m ∅ (b, U) n) :
    RPoolExitsV N (probe 𝔸 S k a, Views.init V) m ∅ b U n := by
  have hs : RPoolStep N (probe 𝔸 S k a, Views.init V) m ∅ (St.init (SSA.Tree.ret b), Views.init U) n :=
    .base (at_main k a) ha (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  have hx := RPoolExitsV.step hs (.done (returned b))
  rw [Finset.union_empty] at hx
  exact hx

theorem probe_ra_exit_step {U : RA.View 𝔸} (hx : RPoolExitsV N (probe 𝔸 S k a, Views.init V) m B b U n) :
    N.ActStep ⟨k, (a, V)⟩ m B (b, U) n := by
  cases hx with
  | done hd => exact (not_done b hd).elim
  | step hs hr =>
    obtain ⟨y, W, ha, rfl⟩ := ra_first hs
    cases hr with
    | done hd => rw [Finset.union_empty, ← (returned y).unique hd]; exact ha
    | step ht _ =>
      cases ht <;> exact (no_node (returned y) (St.threads_init _) ‹_›).elim

/-- A single nonfaulting instruction has no faulting schedule. -/
theorem probe_ra_safe (hn : N.step ⟨k, (a, V)⟩ m ≠ none) :
    ¬ RPoolFaults N (probe 𝔸 S k a, Views.init V) m := by
  rintro ⟨_, _, hr, hf⟩
  cases hr with
  | refl =>
    cases hf
    all_goals
      obtain ⟨rfl, eq⟩ := at_node ‹(probe 𝔸 S k a).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (SSA.Tree.node_act_inj eq)
      cases kinds
    obtain ⟨rfl, _⟩ := SSA.Tree.node_mk_inj eq
    exact hn (by assumption)
  | step hs hr =>
    obtain ⟨y, _, _, rfl⟩ := ra_first hs
    cases hr with
    | refl => cases hf <;> exact no_node (returned y) (St.threads_init _) ‹_›
    | step ht _ => cases ht <;> exact no_node (returned y) (St.threads_init _) ‹_›

/-- A single nonfaulting instruction has no faulting schedule. -/
theorem probe_safe (hn : M.step ⟨k, a⟩ m ≠ none) :
    ¬ M.PoolFaults (probe 𝔸 S k a) m := by
  rintro ⟨_, _, hr, hf⟩
  cases hr with
  | refl =>
    cases hf
    all_goals
      obtain ⟨rfl, eq⟩ := at_node ‹(probe 𝔸 S k a).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (SSA.Tree.node_act_inj eq)
      cases kinds
    obtain ⟨rfl, _⟩ := SSA.Tree.node_mk_inj eq
    exact hn (by assumption)
  | step hs hr =>
    obtain ⟨y, _, rfl⟩ := sc_first hs
    cases hr with
    | refl => cases hf <;> exact no_node (returned y) (St.threads_init _) ‹_›
    | step ht _ => cases ht <;> exact no_node (returned y) (St.threads_init _) ‹_›

theorem probe_ra_faults (hf : N.step ⟨k, (a, V)⟩ m = none) :
    RPoolFaults N (probe 𝔸 S k a, Views.init V) m :=
  ⟨_, _, .refl .., .base (at_main k a) hf⟩

open Silmaril.SSA.MixedSafety
variable {F I : Type} [Nominal 𝔸 F] {El : I → Type} [∀ i, Nominal 𝔸 (El i)]

/-- In a singleton action test the local premise suffices for
every reachable configuration. After the step the pool is done. -/
theorem probe_matches (k : (Atomic.asig 𝔸).Kind) (a : (Atomic.asig 𝔸).Arg k)
    {z : Mem 𝔸} (hm : CheckCAS k a V z) :
    Matches (X := (Atomic.asig 𝔸).Ret k) (probe 𝔸 (signature 𝔸 F El) (.inl k) a, Views.init V) z := by
  intro d n hr i k' a' κ ht
  cases hr with
  | refl =>
    obtain ⟨rfl, eq⟩ := at_node ht
    have kinds := congrArg ActSig.Act.kind (SSA.Tree.node_act_inj eq)
    cases kinds
    obtain ⟨rfl, _⟩ := SSA.Tree.node_mk_inj eq
    exact hm
  | step hs hr =>
    obtain ⟨y, _, _, rfl⟩ := ra_first hs
    change (Atomic.asig 𝔸).Ret k at y
    cases hr with
    | refl => exact (no_node (returned y) (St.threads_init _) ht).elim
    | step ha _ => cases ha <;> exact (no_node (returned y) (St.threads_init _) ‹_›).elim

end Silmaril.Proofs.SSA.MixedSCBounds
