module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.Prefix
public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms

/-! Consequences for Krishnaswami's framed partial and total pool triples. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom SepAlg RAV CASViewRefinement
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {m n p g : Mem A} {V U : RA.View A} {w : Val A} {l : A} {h : Hist A}
  {r : Tree (thrSig A (Atomic.asig A)).R X} {c : Config A X}
  {P : Set (RA.View A × Mem A)} {Q : Set (X × RA.View A × Mem A)}
  {B : Finset A} {x : X}

/-- Project a direct partial triple through the comparison. The bound exit has
a representative satisfying the post with the original frame in erased memory. -/
theorem framed_exit (rel : ErasedLe c m (start r V) m)
    (ht : RPoolTripleV (Atomic.mach A) (St.init r) P Q) (hp : (V, p) ∈ P) (hj : Join p g m)
    (hx : RPoolExitsV (Atomic.mach A) c m B x U n) (F : Finset A) :
    ∃ B' y W q H, Res.mk B (x, erase n) = Res.mk B' (y, H) ∧ Disjoint B' F ∧
      Join (erase q) (erase g) H ∧ V ≤ W ∧ (y, W, q) ∈ Q := by
  obtain ⟨Z, s, run, _, eq⟩ := rel.exits hx
  obtain ⟨B', y, W, q, a, obs, fresh, joined, inc, post⟩ := (ht V p g m hp hj).2 B x Z s run F
  refine ⟨B', y, W, q, erase a, ?_, fresh, erase_join joined, inc, post⟩
  rw [← eq]
  let project := fun z : X × RA.View A × Mem A => (z.1, erase z.2.2)
  have equiv : ∀ (π : FinPerm A) z, project (π • z) = π • project z :=
    fun π z => Prod.ext rfl (erase_smul π z.2.2)
  exact congrArg (Res.map project equiv) obs

/-- The direct total triple additionally excludes divergence and deadlock of
the prefixed program at this framed start. -/
theorem discard_total (fin : Tree.FinSupp A r) (hc : Clocked (Views.init V) m)
    (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l)
    (ht : RPoolTripleTotalV (Atomic.mach A) (St.init r) P Q) (hp : (V, p) ∈ P) (hj : Join p g m) :
    let c := start (discard l w w r) V
    ErasedLe c m (start r V) m ∧ ¬ RPoolDiverges (Atomic.mach A) c m ∧
      ¬ RPoolDeadlocks9BA (Atomic.mach A) c m := by
  have rel := discard_at (w := w) fin hc.chain e seen (hc.bound l h e) (ht.1 V p g m hp hj).1
  obtain ⟨div, dead⟩ := ht.2 V p g m hp hj
  exact ⟨rel, fun d => div (rel.diverges d), fun d => dead (rel.deadlocks d)⟩

private theorem done_no_step (done : c.1.Done x) {d : Config A X}
    (hs : RPoolStep (Atomic.mach A) c m B d n) : False := by
  obtain ⟨σ, v⟩ := c
  have ended := (St.done_iff.mp done).2
  cases hs <;> have bad := ended_node_iff.mp (ended _ _ ‹σ.tree _ = _›) <;> cases bad

theorem done_safe (done : c.1.Done x) : ¬ RPoolFaults (Atomic.mach A) c m := by
  obtain ⟨σ, v⟩ := c
  have ended := (St.done_iff.mp done).2
  rintro ⟨_, _, reach, fault⟩
  cases reach with
  | refl => cases fault <;> have bad := ended_node_iff.mp (ended _ _ ‹σ.tree _ = _›) <;> cases bad
  | step hs _ => exact done_no_step done hs

private theorem ret_done (x : X) : (St.init (Tree.ret x) : St A (Atomic.asig A) X).Done x :=
  ⟨Option.some.inj (St.tree_init_main (Tree.finSupp_ret x)), fun _ _ e => by cases e⟩

private theorem ret_total (x : X) (V : RA.View A) (m : Mem A) :
    RPoolTripleTotalV (Atomic.mach A) (St.init (Tree.ret x)) {(V, m)} {z | z.2.2 = m} := by
  constructor
  · intro W p g n hp hj
    have done : (start (Tree.ret x) W).1.Done x := ret_done x
    refine ⟨done_safe done, fun B y U n' run F => ?_⟩
    cases run with
    | done _ => exact ⟨∅, y, W, p, n, rfl, Finset.disjoint_empty_left _, hj, le_rfl, congrArg Prod.snd hp⟩
    | step hs _ => exact (done_no_step done hs).elim
  · intro W _ _ _ _ _
    have done : (start (Tree.ret x) W).1.Done x := ret_done x
    constructor
    · rintro ⟨D, mem, next⟩
      rcases next _ _ mem with ⟨_, bot⟩ | ⟨_, _, _, hs, _⟩
      · exact not_ended_bot ((St.done_iff.mp done).2 _ _ bot)
      · exact done_no_step done hs
    · rintro ⟨_, _, reach, stuck⟩
      cases reach with
      | refl =>
        rcases stuck with ⟨unfinished, _⟩ | ⟨_, _, _, _, _, blocked⟩
        · exact unfinished ⟨x, done⟩
        · exact Atomic.not_blocked _ _ blocked
      | step hs _ => exact done_no_step done hs

/-- Even a post that ignores the view can distinguish success if it retains raw history. -/
theorem success_changes_post (x : X) (hs : CASOutcomes.Step l w w V m (.inr .unit) U n) :
    let P := {(V, m)}
    let Q : Set (X × RA.View A × Mem A) := {z | z.2.2 = m}
    RPoolTripleTotalV (Atomic.mach A) (St.init (Tree.ret x)) P Q ∧
      ¬ RPoolTripleV (Atomic.mach A) (St.init (discard l w w (Tree.ret x))) P Q := by
  refine ⟨ret_total x V m, fun ht => ?_⟩
  have run : RPoolExitsV (Atomic.mach A) (start (discard l w w (Tree.ret x)) V) m ∅ x U n :=
    (discard_exits_iff (Tree.finSupp_ret x)).mpr ⟨_, _, _, hs, .done (ret_done x)⟩
  obtain ⟨_, _, _, q, _, obs, _, join, _, post⟩ := (ht V m emp m rfl (join_emp m)).2 _ _ _ _ run ∅
  have eq := congrArg (fun z => z.2.2) (Res.eq_of_mk_eq_mk_empty obs.symm).1
  have same : m = n := post.symm.trans ((join_func (join_emp q) join).trans eq)
  exact (same_value_success hs).2.1 (same ▸ MLe.refl m)

end SSA.CASTimestampCollapse.Proofs
