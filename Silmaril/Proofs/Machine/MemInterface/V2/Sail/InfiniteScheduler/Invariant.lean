module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Code
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (Site Issue Local)
open _root_.SSA (St Thr)
open SSA.Pool (tid)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {s z : Site X} {i : Thr Nat} {w v : Protocol.World Nat}
  {held : Bool} {a : Sig.Act} {f : Sig.R a → SchedulerRA.Tree X}

open Silmaril.SSA.MemoryDialects.Typed (continuation)

private theorem distinct {j : Thr Nat} (inv : Invariant root lock (s, w))
    (hi : i ∈ s.pool.threads) (hj : j ∈ s.pool.threads) (ne : j ≠ i) : tid root j ≠ tid root i := by
  intro eq
  cases i <;> cases j <;> unfold tid at eq <;> dsimp only at eq
  · exact ne (congrArg Sum.inl eq)
  · exact inv.2.1 (eq.symm ▸ St.inl_mem_threads.mp hi)
  · exact inv.2.1 (eq ▸ St.inl_mem_threads.mp hj)
  · exact ne rfl

private theorem peer {t : Nat} {op : Sync Nat} (go : Protocol.next w t op = some v)
    {u : Nat} (ne : u ≠ t) (own : w.owner lock = some u) : v.owner lock = some u := by
  unfold Protocol.next at go
  split at go
  · contradiction
  cases op with
  | acquire k | release k =>
    dsimp only at go
    split at go
    next valid =>
      cases Option.some.inj go
      by_cases eq : lock = k
      · subst k; rw [own] at valid; simp_all
      · simp [eq, own]
    next => contradiction
  | spawn j | join j =>
    dsimp only at go
    split at go
    · cases Option.some.inj go; exact own
    · contradiction
  | finish => cases Option.some.inj go; exact own

private theorem resume (inv : Invariant root lock (s, w)) (node : s.pool.tree i = some (SSA.Tree.node a f))
    (b : Sig.R a) (other : ∀ {u}, u ≠ tid root i → w.owner lock = some u → v.owner lock = some u)
    (actor : ∀ (h : Bool), (h → w.owner lock = some (tid root i)) →
      after lock h a.kind a.arg → v.owner lock = some (tid root i)) :
    Invariant root lock (⟨s.pool.setTree i (f b), s.known⟩, v) := by
  refine ⟨inv.1, by simpa only [St.thr_dom_setTree] using inv.2.1, ?_⟩
  intro j tree here
  have hi := St.mem_threads.mpr ⟨_, node⟩
  by_cases eq : j = i
  · subst j
    rw [St.tree_setTree_self hi (continuation node b)] at here
    cases Option.some.inj here
    obtain ⟨h, check, owner⟩ := inv.2.2 _ _ node
    exact ⟨_, (protected_node.mp check).2 b, actor h owner⟩
  · rw [St.tree_setTree_of_ne eq] at here
    obtain ⟨h, check, owner⟩ := inv.2.2 _ _ here
    exact ⟨h, check, fun ok => other (distinct inv hi (St.mem_threads.mpr ⟨_, here⟩) eq) (owner ok)⟩

theorem local_preserves {t : Nat} (inv : Invariant root lock (s, w)) (go : Local root s t z) :
    Invariant root lock (z, w) := by
  cases go with
  | @create i k f node _ _ =>
    have h := resume (v := w) inv node k (fun _ h => h) (fun _ _ no => Bool.noConfusion no)
    exact ⟨Finset.mem_union_left _ inv.1, h.2⟩
  | destroy node _ =>
    exact resume (v := w) inv node .unit (fun _ h => h) (fun _ _ no => Bool.noConfusion no)

theorem mem_preserves {e : XEvent Nat} (inv : Invariant root lock (s, w)) (go : Issue root s (.mem e) z) :
    Invariant root lock (z, w) := by
  cases go with
  | mem st =>
    cases st with
    | @read i a b f node => exact resume inv node (SchedulerRA.value b) (fun _ h => h) (fun _ h => h)
    | write node => exact resume inv node .unit (fun _ h => h) (fun _ h => h)

theorem sync_preserves {t : Nat} {op : Sync Nat} (inv : Invariant root lock (s, w))
    (node : Issue root s (.sync t op) z) (go : Protocol.next w t op = some v) :
    Invariant root lock (z, v) := by
  cases node with
  | @acquire i k f node _ =>
    apply resume inv node .unit (peer go)
    intro h _ hit
    have eq : lock = k := beq_iff_eq.mp hit
    subst k
    unfold Protocol.next at go
    split at go
    · contradiction
    dsimp only at go
    split at go
    · cases Option.some.inj go; simp
    · contradiction
  | release node _ =>
    exact resume inv node .unit (peer go) (fun _ _ no => Bool.noConfusion no)
  | finish _ _ =>
    unfold Protocol.next at go
    split at go
    · contradiction
    cases Option.some.inj go
    exact inv
  | @join i j f node _ =>
    have h := resume inv node .unit (peer go) (fun _ _ no => Bool.noConfusion no)
    refine ⟨h.1, ?_, ?_⟩
    · rw [St.thr_dom_dropThr]
      exact fun bad => h.2.1 (Finset.mem_of_mem_erase bad)
    · intro u tree here
      by_cases eq : u = .inl j
      · subst u; rw [St.tree_dropThr_self] at here; contradiction
      · rw [St.tree_dropThr_of_ne eq] at here
        exact h.2.2 _ _ here
  | @fork i j f node _ fresh =>
    have h := resume inv node (.inl j) (peer go) (fun _ _ no => Bool.noConfusion no)
    have ne : root ≠ j := fun eq => fresh (eq ▸ inv.1)
    refine ⟨Finset.mem_union_left _ inv.1, ?_, ?_⟩
    · simp [St.thr_dom_addThr, St.thr_dom_setTree, ne, inv.2.1]
    · intro u tree here
      by_cases eq : u = .inl j
      · subst u
        rw [St.tree_addThr_self _ _ (continuation node (.inr .unit))] at here
        cases Option.some.inj here
        obtain ⟨_, ok, _⟩ := inv.2.2 _ _ node
        exact ⟨false, (protected_node.mp ok).2 (.inr .unit), by simp⟩
      · rw [St.tree_addThr_of_ne eq] at here
        exact h.2.2 _ _ here

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
