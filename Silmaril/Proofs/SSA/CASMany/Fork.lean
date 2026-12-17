module

public import Silmaril.SSA.CASMany.Fork.Defs
public import Silmaril.Proofs.SSA.CASMany.Init
import Silmaril.Proofs.SSA.CASMany.Roster

public section
namespace SSA.CASMany.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] (l : A)

omit [Infinite A] in
private theorem spawn_supp (k : ℕ) : HasSupp (spawn l k) := by
  refine ⟨{l}, fun π fix => ?_⟩
  have worker : π • loop l (.num 0) = loop l (.num 0) := by
    have hs : Supports (↑({l} : Finset A) : Set A) (Atomic.incr (Atomic.CASUse.IFml A) l) :=
      fun ρ h => by rw [Atomic.smul_incr, h l (by simp)]
    exact Tree.forget_supports hs π fix
  induction k with
  | zero => exact worker
  | succ k ih =>
    erw [spawn, Tree.smul_node]
    congr 1
    funext b
    cases b <;> assumption

private theorem forks_from (m : Mem A) (h : Heap A) (t k : ℕ) (σ : Pool A) (V : Views A)
    (main : σ.tree Thr.main = some (spawn l k))
    (child : ∀ i ∈ σ.threads, i ≠ Thr.main → σ.tree i = some (loop l (.num 0)))
    (seen : ∀ i ∈ σ.threads, (V.view i).ts l = t) :
    ∃ B τ W, RAPath A k (σ, V) m B (τ, W) m ∧ SCPath A k σ h B τ h ∧
      τ.threads.card = σ.threads.card + k ∧ Roster l τ.threads (initial τ.threads) τ ∧
      ∀ i ∈ τ.threads, (W.view i).ts l = t := by
  induction k generalizing σ V with
  | zero =>
    refine ⟨∅, σ, V, .nil .., .nil .., rfl, roster_iff.2 ⟨rfl, ?_⟩, seen⟩
    intro i hi
    by_cases e : i = Thr.main
    · subst i; exact main
    · exact child i hi e
  | succ k ih =>
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
      (supp (𝔸 := A) σ ∪ supp V ∪ supp m ∪ supp h ∪ σ.thr.dom)
    simp only [Finset.mem_union, not_or] at ha
    obtain ⟨⟨⟨⟨fs, fv⟩, fm⟩, fh⟩, fresh⟩ := ha
    let σ' := (σ.setTree Thr.main (spawn l k)).addThr a (loop l (.num 0))
    let V' := V.setView (.inl a) (V.view Thr.main)
    have ra : RPoolStep (Atomic.mach A) (σ, V) m {a} (σ', V') m := .fork main fs fv fm
    have sc : (strong A).PoolStep σ h {a} σ' h := .fork main fs fh
    have ids : σ'.threads = insert (.inl a) σ.threads := by
      unfold σ'
      rw [St.threads_addThr, St.threads_setTree]
    have size : σ'.threads.card = σ.threads.card + 1 := by
      rw [ids, Finset.card_insert_of_notMem (fun e => fresh (St.inl_mem_threads.1 e))]
    have hm : σ'.tree Thr.main = some (spawn l k) :=
      (St.tree_addThr_of_ne Sum.inr_ne_inl _).trans
        (St.tree_setTree_self σ.main_mem_threads (spawn_supp l k))
    have hc : ∀ i ∈ σ'.threads, i ≠ Thr.main → σ'.tree i = some (loop l (.num 0)) := by
      intro i hi ne
      by_cases new : i = .inl a
      · subst i; exact St.tree_addThr_self _ _ (supported l 0)
      have old := (Finset.mem_insert.1 (ids ▸ hi)).resolve_left new
      exact (St.tree_addThr_of_ne new _).trans ((St.tree_setTree_of_ne ne _).trans (child _ old ne))
    have hv : ∀ i ∈ σ'.threads, (V'.view i).ts l = t := by
      intro i hi
      unfold V'
      by_cases new : i = .inl a
      · rw [new, Views.view_setView_self, seen _ σ.main_mem_threads]
      rw [Views.view_setView_of_ne _ new, seen _ ((Finset.mem_insert.1 (ids ▸ hi)).resolve_left new)]
    obtain ⟨_, τ, W, ra', sc', count, post⟩ := ih σ' V' hm hc hv
    exact ⟨_, τ, W, .cons ra ra', .cons sc sc', by omega, post⟩

theorem forked (n : ℕ) (frame : Mem A) (V : RA.View A) (t : ℕ) (ht : 0 < t) :
    let σ := St.init (spawn l n)
    let P := V.set l t
    let m := frame.insert l ⟨Hist.one t ht (.num 0, P)⟩
    let h := (erase frame).set l (.num 0)
    ∃ B τ W, RAPath A n (σ, Views.init P) m B (τ, W) m ∧ SCPath A n σ h B τ h ∧
      τ.threads.card = n + 1 ∧ RState l τ.threads t frame (initial τ.threads) (τ, W) m := by
  dsimp only
  have single {i : Thr A} (mem : i ∈ (St.init (spawn l n)).threads) : i = Thr.main :=
    Finset.mem_singleton.1 (St.threads_init (spawn l n) ▸ mem)
  obtain ⟨B, τ, W, ra, sc, size, ready, seen⟩ := forks_from l
    (frame.insert l ⟨Hist.one t ht (.num 0, V.set l t)⟩) ((erase frame).set l (.num 0)) t n
    (St.init (spawn l n)) (Views.init (V.set l t)) (St.tree_init_main (spawn_supp l n))
    (fun _ hi ne => (ne (single hi)).elim)
    (fun _ hi => by rw [single hi]; exact RA.View.set_ts_self ..)
  rw [St.threads_init, Finset.card_singleton, Nat.add_comm] at size
  exact ⟨B, τ, W, ra, sc, size, init_ra frame ready ht (RA.View.set_ts_self ..) seen⟩

theorem fork_returns (n j : ℕ) (hj : j < n + 1) (frame : Mem A) (V : RA.View A) (t : ℕ) (ht : 0 < t) :
    let σ := St.init (spawn l n)
    let P := V.set l t
    let m := frame.insert l ⟨Hist.one t ht (.num 0, P)⟩
    let h := (erase frame).set l (.num 0)
    let k := n + triangular (n + 1)
    ∃ B U z, RPoolExitsN9BA (Atomic.mach A) k (σ, Views.init P) m B (.num j) U z ∧
      (strong A).PoolExitsN k σ h B (.num j) (erase z) ∧ erase z = (erase frame).set l (.num (n + 1)) := by
  dsimp only
  obtain ⟨B, τ, W, ra, sc, size, inv⟩ := forked l n frame V t ht
  have allowed : j < τ.threads.card := size.symm ▸ hj
  obtain ⟨U, z, exit⟩ := ra_attain inv allowed
  obtain ⟨e, path, stop, ev⟩ := ra_count.1 exit
  obtain ⟨_, _, _, ⟨H, eq, log⟩, _⟩ := ra_complete inv path stop
  have last : erase z = (erase frame).set l (.num (n + 1)) := by
    rw [eq, (frame_values log frame).1, size]
  obtain ⟨f, path', stop'⟩ := sc_count.1 (sc_attain (erase frame) inv.roster allowed)
  have a := ra.append path
  have b := sc.append path'
  rw [size, Finset.union_empty] at a b
  rw [← last] at b
  exact ⟨B, U, z, ra_count.2 ⟨e, a, stop, ev⟩, sc_count.2 ⟨f, b, stop'⟩, last⟩

end SSA.CASMany.Proofs
