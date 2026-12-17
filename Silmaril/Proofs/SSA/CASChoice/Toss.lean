module

public import Silmaril.SSA.CASChoice.Denotation.Defs

public section
namespace SSA.CASChoice.Proofs

open Nom RAV CASWinners
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {m n : Mem A} {V U : RA.View A} {B : Finset A} {x : X} {f : Bit → X}
    {d : St A (Atomic.asig A) X × Views A} {t : Flip.Program A X}

omit [Infinite A] in
theorem toss_supported (fixed : ∀ (π : FinPerm A) b, π • f b = f b) : HasSupp (toss (A := A) f) := by
  refine ⟨∅, fun π _ => ?_⟩
  unfold toss
  rw [Tree.smul_node]
  apply congrArg (Tree.node _)
  funext b
  rcases b with _ | _ <;> exact (Tree.smul_ret π _).trans (congrArg Tree.ret (fixed π _))

omit [Infinite A] in
theorem main_only (ht : HasSupp t) {i : Thr A} {v : Flip.Program A X}
    (h : (St.init t).tree i = some v) : i = Thr.main ∧ v = t := by
  have hi := St.mem_threads.2 ⟨_, h⟩
  rw [St.threads_init, Finset.mem_singleton] at hi
  subst i
  exact ⟨rfl, Option.some.inj (h.symm.trans (St.tree_init_main ht))⟩

private theorem done (x : X) : (St.init (Tree.ret x : Flip.Program A X)).Done x :=
  St.done_iff.2 ⟨St.tree_init_main (Tree.finSupp_ret x),
    fun _ _ here => .inl ⟨_, (main_only (Tree.finSupp_ret x) here).2⟩⟩

theorem ret_no_step :
    ¬ RPoolStep (Atomic.mach A) (St.init (Tree.ret x), Views.init V) m B d n := by
  intro hs
  cases hs <;> exact Tree.ret_ne_node _ _ _ (main_only (Tree.finSupp_ret x) ‹_›).2.symm

noncomputable abbrev flipping (K : Bit → Flip.Program A X) : Flip.Program A X :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.flip), PUnit.unit⟩ K

theorem flip_step {K : Bit → Flip.Program A X} (ht : HasSupp (flipping K))
    (hs : RPoolStep (Atomic.mach A) (St.init (flipping K), Views.init V) m B d n) :
    ∃ b, B = ∅ ∧ d = (St.init (K b), Views.init V) ∧ n = m := by
  cases hs
  all_goals
    obtain ⟨rfl, eq⟩ := main_only ht ‹(St.init _).tree _ = _›
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  rename_i arg κ b _ act
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
  obtain ⟨_, hs, mem, sub, _⟩ := act
  obtain ⟨rfl, rfl, rfl⟩ := RAV.flip_mem (u := PUnit.unit) hs mem sub
  exact ⟨b, rfl, rfl, rfl⟩

private theorem step (ht : HasSupp (toss (A := A) f))
    (hs : RPoolStep (Atomic.mach A) (St.init (toss f), Views.init V) m B d n) :
    ∃ b, B = ∅ ∧ d = (St.init (Tree.ret (f b)), Views.init V) ∧ n = m :=
  flip_step ht hs

theorem toss_exits (ht : HasSupp (toss (A := A) f)) :
    RPoolExitsV (Atomic.mach A) (St.init (toss f), Views.init V) m B x U n ↔
      B = ∅ ∧ U = V ∧ n = m ∧ ∃ b, x = f b := by
  constructor
  · intro run
    cases run with
    | done hd => exact (Tree.ret_ne_node _ _ _ (main_only ht (St.done_iff.1 hd).1).2).elim
    | step hs run =>
      obtain ⟨b, rfl, rfl, rfl⟩ := step ht hs
      cases run with
      | done hd =>
        have eq := (main_only (Tree.finSupp_ret _) (St.done_iff.1 hd).1).2
        exact ⟨Finset.empty_union _, rfl, rfl, b, Tree.ret_inj eq⟩
      | step hs _ => exact (ret_no_step hs).elim
  · rintro ⟨rfl, rfl, rfl, b, rfl⟩
    have op : (Atomic.mach A).ActStep ⟨.inl Std.SEOpD16.flip, (PUnit.unit, U)⟩ n ∅ (b, U) n := by
      refine ⟨_, RAV.step_flip PUnit.unit U n, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      cases b <;> first | exact .inl rfl | exact .inr rfl
    have hs := RPoolStep.base (𝒱 := Views.init U) (St.tree_init_main ht) op
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    have run : RPoolExitsV (Atomic.mach A) (St.init (toss f), Views.init U) n (∅ ∪ ∅) (f b) U n :=
      .step hs (.done (done (f b)))
    simpa only [Finset.empty_union] using run

private theorem reached (ht : HasSupp (toss (A := A) f))
    (run : RPoolReaches (Atomic.mach A) (St.init (toss f), Views.init V) m d n) :
    d = (St.init (toss f), Views.init V) ∨ ∃ b, d = (St.init (Tree.ret (f b)), Views.init V) := by
  cases run with
  | refl => exact .inl rfl
  | step hs tail =>
    obtain ⟨b, _, rfl, _⟩ := step ht hs
    cases tail with
    | refl => exact .inr ⟨b, rfl⟩
    | step hs _ => exact (ret_no_step hs).elim

theorem ret_no_fault : ¬ RPoolFault (Atomic.mach A) (St.init (Tree.ret x), Views.init V) m := by
  intro bad
  cases bad <;> exact Tree.ret_ne_node _ _ _ (main_only (Tree.finSupp_ret x) ‹_›).2.symm

theorem action_no_fault {k : (Atomic.asig A).Kind} {a : (Atomic.asig A).Arg k}
    {κ : (Atomic.asig A).Ret k → Flip.Program A X}
    (ht : HasSupp (Tree.node ⟨.inl k, a⟩ κ : Flip.Program A X))
    (defined : (Atomic.mach A).step ⟨k, (a, V)⟩ m ≠ none) :
    ¬ RPoolFault (Atomic.mach A) (St.init (Tree.node ⟨.inl k, a⟩ κ), Views.init V) m := by
  intro fault
  cases fault
  all_goals
    obtain ⟨rfl, eq⟩ := main_only ht ‹(St.init _).tree _ = _›
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
  exact defined ‹_›

theorem toss_total (ht : HasSupp (toss (A := A) f)) (m : Mem A) (V : RA.View A) :
    let c := (St.init (toss f), Views.init V)
    ¬ RPoolFaults (Atomic.mach A) c m ∧ ¬ RPoolDeadlocks9BA (Atomic.mach A) c m ∧
      ¬ RPoolDiverges (Atomic.mach A) c m := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, run, fault⟩
    rcases reached ht run with rfl | ⟨b, rfl⟩
    · exact action_no_fault ht ((RAV.step_flip PUnit.unit V n).trans_ne (Option.some_ne_none _)) fault
    · exact ret_no_fault fault
  · rintro ⟨_, _, run, ⟨nd, no⟩ | ⟨_, _, _, _, _, blocked⟩⟩
    · rcases reached ht run with rfl | ⟨b, rfl⟩
      · exact no Thr.main ⟨_, St.tree_init_main ht,
          St.enabledT_node _ Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩
      · exact nd ⟨f b, done _⟩
    · exact Atomic.not_blocked _ _ blocked
  · rintro ⟨D, start, again⟩
    obtain ⟨_, bot⟩ | ⟨_, _, _, hs, next⟩ := again _ _ start
    · exact Tree.bot_ne_node _ _ (main_only ht bot).2
    obtain ⟨b, _, rfl, _⟩ := step ht hs
    obtain ⟨_, bot⟩ | ⟨_, _, _, hs, _⟩ := again _ _ next
    · exact Tree.bot_ne_ret _ (main_only (Tree.finSupp_ret (f b)) bot).2
    · exact ret_no_step hs

theorem toss_isolated (hs : HasSupp (toss (A := A) f)) (V : RA.View A) (m : Mem A) :
    Flip.Isolated (St.init (toss f), Views.init V) m := by
  refine .more ?_ ⟨_, _, St.tree_init_main hs,
    St.enabledT_node _ Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩
    (action_no_fault hs ((RAV.step_flip PUnit.unit V m).trans_ne (Option.some_ne_none _))) ?_
  · intro i t h
    rw [(main_only hs h).2]
    exact .act
  · intro _ _ _ s
    obtain ⟨_, _, rfl, rfl⟩ := step hs s
    exact .ret

end SSA.CASChoice.Proofs
