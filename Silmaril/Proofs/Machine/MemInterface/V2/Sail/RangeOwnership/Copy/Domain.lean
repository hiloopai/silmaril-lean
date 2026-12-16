module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Trees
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

open _root_.SSA.RAModelBridge (Access Memory Run Move)
open InfiniteScheduler (Sig)
open Silmaril.SSA.MemoryDialects.Typed (continuation)

private abbrev PoolState := RAModelBridge.Scheduler Nat PUnit

private def Only (σ : PoolState) :=
  ∀ i c, σ.tree i = some c → SSA.Machine.Acts ordinary c

private theorem advance {σ : PoolState} {i : Thr Nat} {a : Sig.Act} {f : Sig.R a → T}
    (h : Only σ) (node : σ.tree i = some (SSA.Tree.node a f)) (b : Sig.R a) :
    Only (σ.setTree i (f b)) := by
  intro u c here
  by_cases eq : u = i
  · subst u
    rw [St.tree_setTree_self (St.mem_threads.mpr ⟨_, node⟩) (continuation node b)] at here
    cases Option.some.inj here
    exact (h _ _ node).node.2 b
  · rw [St.tree_setTree_of_ne eq] at here
    exact h _ _ here

variable {w v : Memory Nat} {r : Nat} {B : Finset Nat}

private theorem access_dom {a : (RAModelBridge.Sig Nat).Act} {b : (RAModelBridge.Sig Nat).Ret a.kind}
    (step : Access w r a B b v) (ok : ordinary ⟨.inl a.kind, a.arg⟩) : v.heap.dom = w.heap.dom := by
  cases step with
  | read => rfl
  | write live _ _ =>
    simp only [Memory.write]
    split <;> simp [Heap.set_dom, live]
  | alloc | free | choice | logical => exact False.elim ok

private theorem move {σ τ : PoolState} (step : Move r σ w B τ v) (h : Only σ) :
    Only τ ∧ v.heap.dom = w.heap.dom := by
  cases step with
  | base node acc _ => exact ⟨advance h node _, access_dom acc (h _ _ node).node.1⟩
  | @fork i f _ t node _ _ =>
    refine ⟨?_, rfl⟩
    intro u c here
    by_cases eq : u = .inl t
    · subst u
      rw [St.tree_addThr_self _ _ (continuation node (.inr .unit))] at here
      cases Option.some.inj here
      exact (h _ _ node).node.2 (.inr .unit)
    · rw [St.tree_addThr_of_ne eq] at here
      exact advance h node (.inl t) _ _ here
  | @join i t f _ node _ =>
    refine ⟨?_, rfl⟩
    intro u c here
    by_cases eq : u = .inl t
    · subst u; rw [St.tree_dropThr_self] at here; contradiction
    · rw [St.tree_dropThr_of_ne eq] at here
      exact advance h node .unit _ _ here
  | detach node _ | newlock node _ _ | acquire node _ | release node _ | destroy node _ =>
    exact False.elim (h _ _ node).node.1

private theorem chain {c d : MixedScheduler.Source PUnit} (hr : Run r c B d) (h : Only c.pool) :
    d.mem.heap.dom = c.mem.heap.dom ∧ Disjoint B c.known := by
  induction hr with
  | refl => exact ⟨rfl, Finset.disjoint_empty_left _⟩
  | step go _ ih =>
    obtain ⟨next, dom⟩ := move go.1 h
    obtain ⟨last, fresh⟩ := ih next
    rw [go.2.2] at fresh
    exact ⟨last.trans dom, Finset.disjoint_union_left.mpr
      ⟨go.2.1, (Finset.disjoint_union_right.mp fresh).1⟩⟩

theorem domain {d : MixedScheduler.Source PUnit} (a : Layout l j n γ)
    (hr : Run s.root (source l j n γ s) B d) :
    d.mem.heap.dom = s.memory.heap.dom ∧ Disjoint B s.memory.heap.dom := by
  have h : Only (source l j n γ s).pool := by
    intro i c ht
    have hi : i ∈ (St.init (SSA.Tree.forget ((program l j n).den γ))).threads :=
      St.mem_threads.mpr ⟨_, ht⟩
    rw [St.threads_init, Finset.mem_singleton] at hi
    subst i
    rw [atFork a] at ht
    cases Option.some.inj ht
    exact forkActs j n
  obtain ⟨dom, fresh⟩ := chain hr h
  exact ⟨dom, fresh.mono_right ((Heap.dom_subset_supp _).trans (Finset.subset_insert ..))⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
