module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Result
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg
noncomputable section

variable {Γ : Ctx sig} {l : Vars Γ} {j : Job} {n : Nat}

open Silmaril.SSA.SeparationInstitution.ReleaseAcquire (Start)
open Silmaril.X86.MemoryModel.Tso (Mem)
open Silmaril.SSA.RangeCSL (In)
variable {γ : (model Nat).env Γ} {s : Start Nat} {m : Mem}

open Silmaril.X86.MemoryModel.Tso (Execution)
open MixedScheduler (Issue site Site)
open InfiniteScheduler (Sig)
open Silmaril.SSA.MemoryDialects.Typed (continuation)

-- As in Adjacent, track the two actual trees. A child load changes
-- its continuation to a write of the returned byte.
private structure Live (q : Site PUnit) (t : Nat) (p c : T) : Prop where
  main : q.pool.tree Thr.main = some p
  child : q.pool.tree (.inl t) = some c
  dom : q.pool.thr.dom = {t}
  mode : q.pool.mode t = some .joinable

variable {q : Site PUnit} {r t k : Nat} {p c : T}

private theorem distinct : Thr.main ≠ Sum.inl t := fun h => nomatch h

private theorem resume {σ : RAModelBridge.Scheduler Nat PUnit} {i : Thr Nat} {a : Sig.Act}
    {f : Sig.R a → T} (node : σ.tree i = some (SSA.Tree.node a f)) (b : Sig.R a) :
    (σ.setTree i (f b)).tree i = some (f b) :=
  St.tree_setTree_self (St.mem_threads.mpr ⟨_, node⟩) (continuation node b)

private theorem spawn (i : Input l j n γ s m) (fresh : t ∉ (source l j n γ s).known) :
    ∃ q, Issue s.root (site (source l j n γ s)) (.sync s.root (.spawn t)) q ∧
      Live q t (parent j t) (worker j n) := by
  obtain ⟨_, _, _, _, rel, _, sub, _⟩ := (total i).certified
  have outside : t ∉ supp (𝔸 := Nat) (source l j n γ s).pool := fun h => fresh (sub (supp_subset rel.corr.supports h))
  have here := atFork (s := s) i.layout
  unfold forked at here
  let σ := (source l j n γ s).pool.setTree Thr.main (parent j t)
  let q : Site PUnit := ⟨σ.addThr t (worker j n), (source l j n γ s).known ∪ {t}⟩
  refine ⟨q, .fork (i := Thr.main) (q := site (source l j n γ s)) here outside fresh, ?_, ?_, ?_, ?_⟩
  · exact (St.tree_addThr_of_ne distinct _).trans (resume here (.inl t))
  · exact St.tree_addThr_self _ t (continuation here (.inr .unit))
  · simp [q, σ, source, RAModelBridge.startAt, St.thr_dom_addThr, St.thr_dom_setTree, St.thr_init, FMap.empty]
  · exact St.mode_addThr_self _ _ _

private theorem peerTurn (h : Live q t (parent j t) c) :
    ∃ q', Issue r q (.mem (.store r j.peer [j.put])) q' ∧ Live q' t (wait t) c := by
  have node := h.main
  unfold parent write at node
  exact ⟨_, .mem (.write node), resume node .unit, (St.tree_setTree_of_ne distinct.symm _).trans h.child,
    (St.thr_dom_setTree ..).trans h.dom, (St.mode_setTree ..).trans h.mode⟩

private theorem childTurn {a : Sig.Act} {f : Sig.R a → T}
    (h : Live q t p (SSA.Tree.node a f)) (b : Sig.R a) :
    Live ⟨q.pool.setTree (.inl t) (f b), q.known⟩ t p (f b) :=
  ⟨(St.tree_setTree_of_ne distinct _).trans h.main, resume h.child b,
    (St.thr_dom_setTree ..).trans h.dom, (St.mode_setTree ..).trans h.mode⟩

private def pending (j : Job) (k : Nat) :=
  write (j.dst + k) (SchedulerRA.value (j.before (j.src + k))) (worker j k)

private theorem readTurn (h : Live q t p (worker j (k + 1))) :
    ∃ q', Issue r q (load j t k) q' ∧ Live q' t p (pending j k) := by
  rw [worker] at h
  exact ⟨_, .mem (.read h.child), childTurn h (SchedulerRA.value _)⟩

private theorem writeTurn (h : Live q t p (pending j k)) :
    ∃ q', Issue r q (store j t k) q' ∧ Live q' t p (worker j k) := by
  unfold pending write at h
  exact ⟨_, .mem (.write h.child), childTurn h .unit⟩

private theorem remaining (h : Live q t p (worker j k)) :
    ∃ q', Execution (Issue r) q (moves j t k) q' ∧ Live q' t p stopped := by
  induction k generalizing q with
  | zero => exact ⟨_, .nil _, h⟩
  | succ k ih =>
    obtain ⟨_, rd, h⟩ := readTurn (r := r) h
    obtain ⟨_, wr, h⟩ := writeTurn (r := r) h
    obtain ⟨_, rest, h⟩ := ih h
    exact ⟨_, .cons rd (.cons wr rest), h⟩

private theorem collect (h : Live q t (wait t) stopped) :
    ∃ q', Execution (Issue r) q [.sync t .finish, .sync r (.join t)] q' ∧ q'.pool.Done .unit := by
  have finish : Issue r q (.sync t .finish) q := .finish h.child (.inr ⟨_, rfl⟩)
  have ready : q.pool.JoinReady t := St.joinReady_iff.mpr ⟨h.mode, _, h.child, .inr ⟨_, rfl⟩⟩
  let last : Site PUnit := ⟨(q.pool.setTree Thr.main (SSA.Tree.ret .unit)).dropThr t, q.known⟩
  have join : Issue r q (.sync r (.join t)) last := .join h.main ready
  have ret : last.pool.tree Thr.main = some (SSA.Tree.ret .unit) :=
    (St.tree_dropThr_of_ne distinct).trans (resume h.main .unit)
  have alone : last.pool.thr.dom = ∅ := by
    simp [last, St.thr_dom_setTree, St.thr_dom_dropThr, h.dom]
  refine ⟨last, .cons finish (.cons join (.nil _)), Option.some.inj ret, ?_⟩
  intro a _ ha
  have hm := (last.pool.thr.hdom a).mpr (by rw [ha]; exact Option.some_ne_none _)
  simp [alone] at hm

theorem issues (i : Input l j (k + 1) γ s m) (fresh : t ∉ (source l j (k + 1) γ s).known) :
    ∃ q, Execution (Issue s.root) (site (source l j (k + 1) γ s)) (word j s.root t k) q ∧ q.pool.Done .unit := by
  obtain ⟨_, fork, h⟩ := spawn i fresh
  obtain ⟨_, rd, h⟩ := readTurn (r := s.root) h
  obtain ⟨_, peer, h⟩ := peerTurn (r := s.root) h
  obtain ⟨_, wr, h⟩ := writeTurn (r := s.root) h
  obtain ⟨_, rest, h⟩ := remaining (r := s.root) h
  obtain ⟨_, tail, ret⟩ := collect (r := s.root) h
  exact ⟨_, .cons fork (.cons rd (.cons peer (.cons wr (rest.append tail)))), ret⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
