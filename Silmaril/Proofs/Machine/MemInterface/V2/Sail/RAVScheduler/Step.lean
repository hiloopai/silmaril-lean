module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Bytes
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

open Silmaril.SSA.MemoryDialects.Typed (continuation)
variable {s r : MixedScheduler.Site X} {w w' : Protocol.World Nat} {i : Thr Nat}
  {σ : SSA.RAModelBridge.Scheduler Nat X} {τ : Pool X} {tree t : SchedulerRA.Tree X}

theorem decode (inv : Invariant root lock (s, w)) (node : s.pool.tree i = some tree) :
    slot root (tid root i) = i := by
  cases i with
  | inr u => simp [slot, tid, Thr.main]
  | inl a =>
    have neq : a ≠ root := fun eq => inv.2.1 (eq ▸ St.inl_mem_threads.mp (St.mem_threads.mpr ⟨_, node⟩))
    simp [slot, tid, neq]

private theorem pending (h : Matches σ τ) (node : σ.tree i = some tree) :
    τ.tree i = some (translate tree) := by rw [h.trees, node]; rfl

theorem advance (h : Matches σ τ) (node : σ.tree i = some tree) (hs : SSA.HasSupp t) :
    Matches (σ.setTree i t) (τ.setTree i (translate t)) := by
  refine ⟨?_, by rw [St.lk_setTree, St.lk_setTree, h.locks], fun a => by
    rw [St.mode_setTree, St.mode_setTree, h.modes]⟩
  intro j
  by_cases he : j = i
  · subst j
    rw [St.tree_setTree_self (St.mem_threads.mpr ⟨_, node⟩) hs,
      St.tree_setTree_self (St.mem_threads.mpr ⟨_, pending h node⟩) (translate_supported hs)]
    rfl
  · rw [St.tree_setTree_of_ne he, St.tree_setTree_of_ne he, h.trees]

theorem set_lock (h : Matches σ τ) (k : Nat) (b : SSA.LockSt) :
    Matches (σ.setLock k b) (τ.setLock k b) := by
  exact ⟨h.trees, by rw [St.lk_setLock, St.lk_setLock, h.locks], h.modes⟩

private theorem data {e : XEvent Nat} (inv : Invariant root lock (s, w))
    (h : Aligned root lock (s, w) u c) (issue : SchedulerRA.Issue root s.pool e σ)
    (sc : SCStep u e v) (ok : Allowed lock c.mem.dom (.effect e.thread (.mem e))) :
    ∃ d, Turn root c (.effect e.thread (.mem e)) d ∧
      Aligned root lock (⟨σ, s.known⟩, w) v d ∧ d.mem.dom = c.mem.dom := by
  have own := access inv (.mem issue)
  cases issue with
  | @read i a b f node =>
    change w.owner lock = some (tid root i) at own
    have id := decode inv node
    have cur : SSA.RAV.Cur (c.views.view i) c.mem := by simpa [carrier, own, id] using h.current
    cases sc with
    | load _ _ _ load =>
      have bytes : u a = some b := by cases ha : u a <;> simp_all [readMem]
      have hb : (SSA.RAV.erase c.mem).val a = some (value b) := by simp [h.bytes a, bytes]
      have go := (pending h.code node).trans (congrArg some (translate_read a f))
      refine ⟨_, .read go (read_now cur hb), ⟨advance h.code node (continuation node _), h.bytes, ?_⟩, rfl⟩
      simpa [carrier, own, id, SSA.RAV.Views.view_setView_self] using cur
  | @write i a b f node =>
    change w.owner lock = some (tid root i) at own
    have id := decode inv node
    have cur : SSA.RAV.Cur (c.views.view i) c.mem := by simpa [carrier, own, id] using h.current
    cases sc
    change a ∈ c.mem.dom at ok
    let n := (c.views.view i).ts a + 1
    have ht : 0 < n := Nat.succ_pos _
    have later : (c.views.view i).ts a < n := Nat.lt_succ_self _
    have go := (pending h.code node).trans (congrArg some (translate_write _ f))
    refine ⟨_, .write go (write_later cur ok n ht later), ⟨advance h.code node (continuation node _), ?_, ?_⟩, ?_⟩
    · dsimp only; rw [SSA.RAV.erase_wr]; exact store_agrees h.bytes a b
    · simpa [carrier, own, id, SSA.RAV.Views.view_setView_self] using cur.wr later.le ht (value b)
    · simp [SSA.RAV.wr, ok]

private theorem sync {t : Nat} {op : Sync Nat} (inv : Invariant root lock (s, w))
    (h : Aligned root lock (s, w) u c) (issue : MixedScheduler.Issue root s (.sync t op) r)
    (next : Protocol.next w t op = some w') (ok : Allowed lock c.mem.dom (.effect t (.sync t op))) :
    ∃ d, Turn root c (.effect t (.sync t op)) d ∧ Aligned root lock (r, w') u d ∧ d.mem.dom = c.mem.dom := by
  cases issue with
  | fork | join | finish => exact ok.elim
  | @acquire i k f node free =>
    change k = lock at ok
    subst k
    simp [Protocol.next] at next
    obtain ⟨_, own, rfl⟩ := next
    have go := (pending h.code node).trans (congrArg some (translate_thread .acquire lock f))
    refine ⟨_, .acquire go (by rw [h.code.locks]; exact free),
      ⟨set_lock (advance h.code node (continuation node _)) _ _, h.bytes, ?_⟩, rfl⟩
    have cur : SSA.RAV.Cur (c.views.lock lock) c.mem := by simpa [carrier, own] using h.current
    simp only [carrier, Function.update_self, decode inv node, SSA.RAV.Views.view_dropLock,
      SSA.RAV.Views.view_setView_self]
    exact cur.mono (SSA.RA.View.le_sup_right _ _)
  | @release i k f node held =>
    change k = lock at ok
    subst k
    simp [Protocol.next] at next
    obtain ⟨_, own, rfl⟩ := next
    have go := (pending h.code node).trans (congrArg some (translate_thread .release lock f))
    refine ⟨_, .release go (by rw [h.code.locks]; exact held),
      ⟨set_lock (advance h.code node (continuation node _)) _ _, h.bytes, ?_⟩, rfl⟩
    simpa [carrier, own, decode inv node, SSA.RAV.Views.lock_setLock_self] using h.current

variable {x y : RawState X}

/-- Lift one raw typed turn from the given history, preserving the carrier and all trees. -/
theorem lift_turn (inv : Invariant root lock x) (h : Aligned root lock x u c)
    (go : (Protocol.schedule (raw root)).Tr x z y)
    (ok : Allowed lock c.mem.dom z) (sc : lift Protocol.step u z v) :
    ∃ d, Turn root c z d ∧ Aligned root lock y v d ∧ d.mem.dom = c.mem.dom := by
  obtain ⟨s, w⟩ := x
  obtain ⟨r, w'⟩ := y
  cases z with
  | env | silent => exact ok.elim
  | effect t a =>
    have issue := (MixedScheduler.effect (annotate_step inv go).2).1
    change MixedScheduler.Issue root s a r at issue
    obtain ⟨cmd, b, _, offers⟩ := go.1
    cases cmd with
    | inl cmd =>
      cases a with
      | sync => exact offers.elim
      | mem e =>
        obtain ⟨_, same, obs⟩ := offers
        change w' = w at same
        subst w'
        have actor : t = e.thread := by cases obs <;> rfl
        subst t
        cases issue with
        | mem st => exact data inv h st sc ok
    | inr op =>
      obtain ⟨rfl, next⟩ := offers
      change v = u at sc
      subst v
      exact sync inv h issue next ok

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs
