module

public import Silmaril.Proofs.SSA.CASContinuation.Names

/-! Expose the first step of each run with fresh names outside a
chosen finite set. Return representatives may change. -/

public section
namespace SSA.CASContinuation.Proofs

open Nom RAV CASChoice
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {m n : Mem A} {B : Finset A}

section Exit
variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A (S.withView A) (Mem A)} {c : St A S X × Views A}
  {x : X} {V : RA.View A}

private abbrev Raw := (St A S X × Views A) × Mem A

private def Avoid (M : Machine A (S.withView A) (Mem A)) (F : Finset A)
    (a : Raw (S := S) (A := A) (X := X)) (B : Finset A) (b : Raw (S := S) (A := A) (X := X)) :=
  RPoolStep M a.1 a.2 B b.1 b.2 ∧ Disjoint B F

private theorem complete {F : Finset A} {a b : Raw (S := S) (A := A) (X := X)}
    (h : Machine.Chain (Avoid M F) a B b) (done : b.1.1.Done x) :
    RPoolExitsV M a.1 a.2 B x (b.1.2.view Thr.main) b.2 := by
  induction h with
  | refl => exact .done done
  | step hs _ ih => exact .step hs.1 (ih done)

theorem exit_next (equiv : M.Equivariant) (en : ∃ i, c.1.Enabled i)
    (h : RPoolExitsV M c m B x V n) (F : Finset A) :
    ∃ C d p E y W q, RPoolStep M c m C d p ∧ Disjoint C F ∧
      RPoolExitsV M d p E y W q ∧ Res.mk B (x, V, n) = Res.mk (C ∪ E) (y, W, q) := by
  obtain ⟨_, y, q, d, _, path, rfl, done, eq⟩ :=
    RPoolExitsV.chain equiv (fun c m a => (c, m) = a) (fun _ => F) (Avoid M F)
      (fun _ _ _ _ _ _ h hs fr => by subst_vars; exact ⟨_, ⟨hs, fr⟩, rfl⟩) h rfl
  cases path with
  | refl => exact (St.not_done_of_enabled en.choose_spec ⟨_, done⟩).elim
  | step hs rest => exact ⟨_, _, _, _, y, _, q, hs.1, hs.2, complete rest done, eq⟩

end Exit

variable {c d : Cfg A X}

inductive Event (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] where
  | ret (z : Res A (X × Heap A))
  | fault
  | div
  | dead

@[expose] def May (c : Cfg A X) (m : Mem A) : Event A X → Prop
  | .ret z => Returns c m z
  | .fault => RPoolFaults (machine A) c m
  | .div => RPoolDiverges (machine A) c m
  | .dead => RPoolDeadlocks9BA (machine A) c m

@[expose] noncomputable def hide (B : Finset A) : Event A X → Event A X
  | .ret z => .ret (Res.nu B z)
  | o => o

theorem hide_empty (o : Event A X) : hide ∅ o = o := by
  cases o <;> simp [hide, Res.nu_empty]

theorem hide_union (B C : Finset A) (o : Event A X) : hide (B ∪ C) o = hide B (hide C o) := by
  cases o <;> try rfl
  rename_i z
  induction z using Res.ind with
  | h D p => simp only [hide, Res.nu_mk, Finset.union_assoc]

theorem may_iff (same : Same c m d n) (o : Event A X) : May c m o ↔ May d n o := by
  cases o
  · exact same.returns _
  · exact same.faults
  · exact same.diverges
  · exact same.deadlocks

theorem may_step {o : Event A X} (hs : RPoolStep (machine A) c m B d n) (h : May d n o) :
    May c m (hide B o) := by
  cases o with
  | ret z =>
    obtain ⟨C, x, p, run, rfl⟩ := h
    exact ⟨_, x, p, .step hs run, (Res.nu_mk ..).symm⟩
  | fault | dead =>
    obtain ⟨_, _, reach, bad⟩ := h
    exact ⟨_, _, .step hs reach, bad⟩
  | div => exact RPoolDiverges.of_step hs h

private theorem faults {k : ℕ} (h : RPoolFaultsIn (machine A) k c m) : May c m .fault := by
  induction k generalizing c m with
  | zero => exact ⟨_, _, .refl .., h⟩
  | succ k ih =>
    obtain ⟨_, _, _, hs, rest⟩ := h
    exact may_step hs (ih rest)

private theorem deadlocks {k : ℕ} (h : RPoolDeadlocksIn (machine A) k c m) : May c m .dead := by
  induction k generalizing c m with
  | zero => exact ⟨_, _, .refl .., h⟩
  | succ k ih =>
    obtain ⟨_, _, _, hs, rest⟩ := h
    exact may_step hs (ih rest)

theorem may_next {o : Event A X} (en : ∃ i, c.1.Enabled i)
    (nf : ¬ RPoolFault (machine A) c m) (ns : ¬ RPoolStuck9BA (machine A) c m)
    (nb : ¬ ∃ i, c.1.tree i = some ⊥) (h : May c m o) (F : Finset A) :
    ∃ C d p u, RPoolStep (machine A) c m C d p ∧ Disjoint C F ∧ May d p u ∧ o = hide C u := by
  cases o with
  | ret z =>
    obtain ⟨_, _, _, run, rfl⟩ := h
    obtain ⟨_, exit⟩ := run.exitsV
    obtain ⟨C, _, _, E, y, W, q, hs, fr, tail, eq⟩ := exit_next Atomic.machW_equivariant en exit F
    exact ⟨_, _, _, .ret (Res.mk E (y, erase q)), hs, fr, ⟨_, _, _, tail.exits, rfl⟩,
      congrArg Event.ret ((project eq).trans (Res.nu_mk ..).symm)⟩
  | fault =>
    obtain ⟨_ | k, run⟩ := RPoolFaults.faultsIn h
    · exact (nf run).elim
    · obtain ⟨_, _, _, hs, fr, rest⟩ := RPoolFaultsIn.avoid Atomic.machW_equivariant run F
      exact ⟨_, _, _, .fault, hs, fr, faults rest, rfl⟩
  | dead =>
    obtain ⟨_ | k, run⟩ := RPoolDeadlocks9BA.deadlocksIn h
    · exact (ns run).elim
    · obtain ⟨_, _, _, hs, fr, rest⟩ := RPoolDeadlocksIn.avoid Atomic.machW_equivariant run F
      exact ⟨_, _, _, .dead, hs, fr, deadlocks rest, rfl⟩
  | div =>
    obtain bot | ⟨_, _, _, hs, fr, rest⟩ := RPoolDiverges.step_avoid Atomic.machW_equivariant h F
    · exact (nb bot).elim
    · exact ⟨_, _, _, .div, hs, fr, rest, rfl⟩

end SSA.CASContinuation.Proofs
