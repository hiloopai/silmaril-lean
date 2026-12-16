module

import Silmaril.SSA.CSLAudit.Thms

/-! Exercise the combined import without opening implementation modules. -/

open SSA SSA.Ref SSA.SepAlg SSA.ClosedPoolSafety
open Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

section Regions

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {A : S.Ty}

example (hw : NomSepAlg.W1 𝔸 W) (P F : CAssn T (A :: Γ)) (φ : Fx) :
    Concurrent.Region .part ((LTyR.arr A P φ).wk.star F) (CTm.retVar T Γ A) (P.star F) :=
  ((Concurrent.Region.retVar (μ := .tot) P φ).frame hw F).forget

end Regions

-- Equality may transfer nb without supplying the missing heap resource.
example :
    ∃ τ v, (Std.model ℕ).M.PoolReaches (closedPool (Conflict.program (𝔸 := ℕ))) emp τ v ∧
      unavailableInhale τ v := by
  obtain ⟨hp, _, he, hn, block, _⟩ := Concurrent.partial_nb_can_block (emp : Heap ℕ)
  by_contra h
  exact (he.nb_iff hn hp (join_emp emp)).mpr (fun τ v reach bad => h ⟨τ, v, reach, bad⟩) block

example (w : Heap ℕ) :
    ¬ (Std.model ℕ).M.PoolDeadlocks (closedPool (inhaleName (𝔸 := ℕ))) w :=
  inhaleName_runs w

-- Dynamic allocation, two fractional permissions, fork and join, protected
-- writes, release, destruction and free. No assumption on nb or on the frame.
example (w : Heap ℕ) :
    Native.Runs (Std.model ℕ).M.withSched .tot Std.run2 {emp} (Machine.plus (exitPostT Std.post2)) ∧
      ∃ B x v, (Std.model ℕ).M.PoolExits (closedPool (Std.prog2 (𝔸 := ℕ))) w B x v :=
  ⟨Dynamic.protected_total ℕ, prog2_exit w⟩

#check Concurrent.Label.fix_tot
#check Concurrent.Region.inhale_tot
#check Concurrent.Valid.frame_lab
#check Concurrent.Region.total_prefix
#check standard_progress
#check Native.total_thread_iff
#check ReleaseAcquire.CAS.protected_program
#check ReleaseAcquire.CAS.unfair_poll
#check SSA.Std.prog1_returns
#check SSA.Std.prog3_ctxEq
#check SSA.Machine.TEq.showsInf

section Processes

open Silmaril.Logic.Separation (Resource)

variable (R : Resource)

-- Every step increments the shared counter and preserves the whole resource.
private def tick : Process R Nat Unit :=
  Process.atomic (fun _ _ => False) (fun s w t v => t = s + 1 ∧ v = w)

private theorem tick_total (I P : Set R.carrier) :
    (tick R).Total (fun _ => I) P (fun _ => P) := by
  apply Process.total_atomic_iff.mpr
  refine ⟨Process.atomic_iff.mpr ?_, fun s _ w _ => ⟨s + 1, w, rfl, rfl⟩⟩
  exact fun _ _ _ hw => ⟨id, fun _ _ e => e.2.symm ▸ hw⟩

-- Both annotations, two bank predicates, and the same concrete frame in
-- one simultaneous split. The two possible orders are unconstrained.
example (I J P Q : Set R.carrier) (f w : R.carrier)
    (hw : w ∈ R.sep (R.sep (R.sep P Q) {f}) (R.sep I J))
    (z : ((tick R).forkJoin (tick R)).Config)
    (run : ((tick R).forkJoin (tick R)).Reaches (((tick R).forkJoin (tick R)).start, 0, w) z) :
    z.2.2 ∈ R.sep (R.sep (R.sep {a | (tick R).Must (fun _ => R.sep I J) (fun _ => P) z.1.1 a}
      {b | (tick R).Must (fun _ => R.sep I J) (fun _ => Q) z.1.2 b}) {f}) (R.sep I J) ∧
      ∃ y x, ((tick R).forkJoin (tick R)).Reaches z y ∧ ((tick R).forkJoin (tick R)).exits y.1 x := by
  have hc := tick_total R (R.sep I J) P
  have hp := tick_total R (R.sep I J) Q
  exact ⟨hc.forkJoin_prefix hp hw run, ((hc.forkJoin hp).completion hw run).2⟩

example (L : Set R.carrier) :
    (Mutex.acquire R).Triple (Mutex.bank R L) {R.unit} (fun _ => L) ∧
      ¬ (Mutex.acquire R).Total (Mutex.bank R L) {R.unit} (fun _ => L) :=
  ⟨Mutex.acquire_triple L, Process.acquire_not_total L⟩

end Processes
