module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.ReturningDefs
public import Silmaril.SSA.Refinement.SchedulerAdequacy.Prefixes
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Reservation

/-! A reachable nonprincipal result in Neel Krishnaswami’s annotated pool.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.SchedulerAdequacy.ReturningChild.Proofs

open Nom SepAlg Pool Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {M : Machine A (Std.modelD16 A).sig (Heap A)} {l t : A} {g : Resources A}
  {r : A → Code A} {D : Finset A}

local notation "sem" => Std.Fml.sem
local notation "owned" => part l (Val.num 0)
local notation "idle" => Pool.Env.still PUnit g

/-- The fresh child returns without changing its running table entry.
The surviving join cannot fire. Both observations use the same endpoint. -/
theorem child_result (fit : Fits sem (Cfg.closed t (spawn l r) owned) g) :
    ∃ B K ρ a, RunG M sem g D (Cfg.closed t (spawn l r) owned) B K ρ ∧
      a ≠ t ∧ ρ.out.val a = some (.unit, emp) ∧ ρ.th.val a = some (zero l, .running) ∧
      ρ.pool.dom = {t} ∧ (sys M sem idle).Dead (K, ρ, .unit) := by
  let σ := Cfg.closed t (spawn l r) owned
  obtain ⟨z, hz⟩ := fit
  have ht : σ.pool.val t = some (spawn l r, owned) := FMap.val_single_self ..
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert t (D ∪ supp z.1 ∪ z.2.2.2.dom))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ha
  obtain ⟨ne, ⟨hD, hw⟩, htoks⟩ := ha
  obtain ⟨p, st⟩ := LocalOutcomes.fork_step (M := M) (i := a) hz ht (Std.precise _)
    (q := emp) rfl (join_comm (join_emp owned)) (fun h => ne (Finset.mem_singleton.mp h))
    (Finset.notMem_empty _) rfl htoks
  let τ := (((σ.setThr a (Tree.ret .unit) emp).withTbl
    (σ.toTbl.thIns a (zero l, .running))).setThr t (joinN a (r a)) p).setTok a (zero l)
  have child : τ.pool.val a = some (Tree.ret .unit, emp) :=
    (FMap.val_insert_of_ne _ ne _).trans (FMap.val_insert_self ..)
  let ρ := (τ.dropThr a).putOut a .unit emp
  have fork : (sys M sem idle).step (D, σ, .unit) (D ∪ {a} ∪ supp z.1, τ, .unit) :=
    .mk hz st (Finset.disjoint_singleton_left.mpr fun h => (Finset.mem_union.mp h).elim hD hw)
  obtain ⟨z', hz'⟩ := st.fits ⟨_, hz⟩
  have ret : Step M sem τ g a ∅ ∅ ρ := .ret child
  let K := D ∪ {a} ∪ supp z.1 ∪ ∅ ∪ supp z'.1
  have path : (sys M sem idle).Reach (D, σ, .unit) (K, ρ, .unit) :=
    (Relation.ReflTransGen.single (.inl fork)).tail (.inl (.mk hz' ret (Finset.disjoint_empty_left _)))
  have main : ρ.pool.val t = some (joinN a (r a), p) :=
    (FMap.val_erase_of_ne _ (Ne.symm ne)).trans (FMap.val_insert_self ..)
  have alone : ρ.pool.dom = {t} := by
    change (insert t (insert a ({t} : Finset A))).erase a = {t}
    ext i
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hs : Shape l σ := shape_start (T := Tbl.nil) (o := none) (t := t) (r := r)
  have live : Shape l ρ := shape_step (shape_step hs hz st) hz' ret
  obtain ⟨B, run⟩ := reach_still_iff.mp path
  refine ⟨B, K, ρ, a, run, ne, FMap.val_insert_self .., FMap.val_insert_self .., alone, shape_not_bot live, ?_⟩
  rintro _ (step | ⟨_, mv⟩)
  · cases step with
    | mk hf hs _ =>
      have hi := hs.mem_pool
      rw [alone, Finset.mem_singleton] at hi
      cases hi
      exact no_join hf main (reserve (live _ _ _ main) rfl) hs
  · cases mv with | mk _ h _ _ _ => exact h

theorem not_validRuns (Q : Finset A → Set (PUnit × Resources A)) :
    ¬ ValidRuns M sem Q (fun _ => ∅) D (spawn l r) owned := by
  intro hv
  let K := insert l (D ∪ supp owned)
  have start : Start (Pool.Env.still PUnit (emp : Resources A)) K Tbl.nil l owned none .unit :=
    start_still (by simp [supp_emp]) (Finset.mem_insert_self ..) (by unfold K; grind)
  have fit : Fits sem (Cfg.closed l (spawn l r) owned) emp := ⟨_, fitsAt_closed (join_emp _)⟩
  obtain ⟨B, _, _, a, run, ne, out, _⟩ := child_result (M := M) (D := K) fit
  have ok := hv.runs _ _ _ _ _ _ (by unfold K; grind) start (stopOk_empty none) fit
    _ _ .unit (reach_still_iff.mpr ⟨B, run⟩)
  exact ne (ok.out a _ _ out).1

end SSA.Refinement.SchedulerAdequacy.ReturningChild.Proofs
