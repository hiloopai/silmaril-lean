module

public import Silmaril.SSA.OuterSoundness.RA.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms

import Silmaril.Proofs.SSA.OuterSoundness.RA.Observations

/-! # From Krishnaswami's closed pool observations to RA executions -/

public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg RAModelBridge
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {m : Memory A} {h g : Heap A} {c d : Config A X}

omit [Infinite A] in
theorem Entry.initial (root : A) (g : Heap A) : Entry root (Memory.initial g) emp g :=
  ⟨initial_wf _, join_comm (join_emp g), initial_visible⟩

omit [Infinite A] in
/-- At empty ownership the whole projected heap can serve as the outside frame. -/
theorem Entry.empty (root : A) (hw : m.WF) : Entry root m emp m.heap :=
  ⟨hw, join_comm (join_emp _), fun _ hx => (Finset.notMem_empty _ hx).elim⟩

theorem Entry.known (e : Entry root m h g) :
    supp (𝔸 := A) ((h, emp) : Part A (Heap A) (Std.thr A).Fml) ⊆ insert root (supp m.heap) := by
  rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty, Heap.w1 _ _ _ e.split]
  exact Finset.subset_union_left.trans (Finset.subset_insert _ _)

theorem pool {a b : (Std.thr A).Tr X} (e : Entry root m h g)
    (eq : Pool.Equiv (Std.model A).Mt (Std.thr A).sem (insert root (supp m.heap)) a b (h, emp)) :
    Agreement root (startAt root a m) (startAt root b m) :=
  Proofs.pool e eq

theorem Agreement.symm (eq : Agreement root c d) : Agreement root d c :=
  ⟨eq.right, eq.left, eq.safe', eq.safe, eq.outcomes.symm⟩

theorem Agreement.returns (eq : Agreement root c d) (o : Res A (X × Heap A)) :
    Returns root c o ↔ Returns root d o :=
  Proofs.returns eq o

theorem Agreement.diverges (eq : Agreement root c d) : Diverges root c ↔ Diverges root d :=
  Proofs.diverges eq

/-- Replay any actual finite exit up to renaming of private names. -/
theorem Agreement.match_exit (eq : Agreement root c d) {B : Finset A} {x : X} {e : Config A X}
    (run : Exits root c B x e) :
    ∃ B' y f, Exits root d B' y f ∧ Res.mk B (x, e.mem.heap) = Res.mk B' (y, f.mem.heap) :=
  (eq.returns _).mp ⟨_, _, _, run, rfl⟩

theorem Agreement.trans {e : Config A X} (h : Agreement root c d) (k : Agreement root d e) :
    Agreement root c e :=
  ⟨h.left, k.right, h.safe, k.safe', h.outcomes.trans k.outcomes⟩

/-- Different initial histories can be compared once each has its own certificate. -/
theorem same_projection (hc : Certified root c) (hd : Certified root d)
    (fc : ¬ Faults root c) (fd : ¬ Faults root d)
    (hs : c.pool = d.pool) (hw : c.mem.heap = d.mem.heap) : Agreement root c d :=
  ⟨hc, hd, fc, fd, by rw [out_eq hc, out_eq hd, hs, hw]⟩

/-- Transport an arbitrary framed partial postcondition. -/
theorem Agreement.correct (eq : Agreement root c d) {Q : Set (X × Heap A)}
    (ht : Correct root d g Q) : Correct root c g Q := by
  refine ⟨eq.left, eq.safe, fun _ _ _ he => ?_⟩
  obtain ⟨_, _, _, he', same⟩ := eq.match_exit he
  rw [same]; exact ht.post _ _ _ he'

variable {s t : Spin.State A X}

theorem spinReturns_iff (s : Spin.State A X) (o : Res A (X × Heap A)) :
    SpinReturns root s o ↔ Returns root s.decode o :=
  Proofs.spinReturns_iff s o

/-- All finite observations transfer even with unfair retries. -/
theorem Agreement.spin (eq : Agreement root s.decode t.decode) :
    ¬ Spin.Faults root s ∧ ¬ Spin.Faults root t ∧
      ∀ o, SpinReturns root s o ↔ SpinReturns root t o :=
  ⟨mt Spin.faults_iff.mp eq.safe, mt Spin.faults_iff.mp eq.safe', fun o =>
    (spinReturns_iff s o).trans ((eq.returns o).trans (spinReturns_iff t o).symm)⟩

/-- Necessary and sufficient additional condition for equality of unfair spin divergence. -/
theorem Agreement.spin_divergence (eq : Agreement root s.decode t.decode) :
    (Spin.Diverges root s ↔ Spin.Diverges root t) ↔
      (Diverges root s.decode ∨ (CanRetry root s ↔ CanRetry root t)) := by
  rw [Spin.diverges_iff, Spin.diverges_iff, ← eq.diverges]
  by_cases hd : Diverges root s.decode <;> simp [hd, CanRetry]

end SSA.OuterSoundness.RA
