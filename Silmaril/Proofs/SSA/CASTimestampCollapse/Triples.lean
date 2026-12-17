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

end SSA.CASTimestampCollapse.Proofs
