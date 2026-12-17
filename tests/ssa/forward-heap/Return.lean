module

import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdCont.Thms
import all tests.ssa.«forward-step».Return
import all tests.ssa.«forward-heap».Clients

/-! Neel Krishnaswami's heap comparison after a real thread
returns on the standard SC heap. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V30ccd958.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open _root_.SSA.Vc314fd3e.SC.Pool.Examples
open _root_.SSA.V4e6bef02.SC.Pool.Examples
open _root_.SSA.V15c66f83.SC.Pool.Examples
open scoped ProdAlg

noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

/-- Thread 3 has a pending result in a matched state. Its unchanged
rest product supplies the invariant required by the later relation. -/
theorem heapAfterReturn :
    (sys M sem realEnv).step realState returned ∧
    ∃ (θ : FinPerm ℕ) (gh : SSA.V4648594c.SC.Pool.BkGh ℕ) (l : LazyReach.State S target),
      (sys M sem target).step first l ∧ θ 3 = 3 ∧ l.2.1.out.val 3 = some ((), emp) ∧
      SSA.V0ec8184a.SC.Pool.FwdAt M sem E owns ∅ Rs F id next θ [] gh beginRest returned l ∧
      SSA.V15c66f83.SC.Pool.HeapRel (θ • reported) (θ • (emp : R))
        l.2.1 (SSA.Ve2a996fe.SC.Pool.LzSt.shown beginRest) := by
  obtain ⟨real, θ, gh, l, step, _, fixes, out, rel⟩ := matchedReturn
  have product := (Clients.productIff laws).mpr ⟨rel, pre.libProd⟩
  exact ⟨real, θ, gh, l, step, fixes, out, product, FwdAt.heapRel laws product⟩

/-- Collect the pending result. The resumed real rest has thread 3.
Hence the target lies in the backward-invariant phase of the heap proof. -/
theorem heapAfterCollection :
    (sys M sem realEnv).move returned false finalState ∧
    resumed.pool ≠ FMap.empty ∧
    ∃ (l s l' : LazyReach.State S target) (θ : FinPerm ℕ)
      (x : SSA.V2a3fbcd1.SC.Pool.LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ)
        (SSA.SC.Pool.LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ) E.Q)),
      (sys M sem target).step first l ∧
      (sys M sem target).move l false s ∧
      Relation.ReflTransGen (fun a b => (sys M sem target).move a false b) s l' ∧
      l'.2.2 = Sum.inl x ∧
      SSA.V15c66f83.SC.Pool.HeapRel (θ • cleared) (θ • (emp : R))
        l'.2.1 (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := by
  have alive : resumed.pool ≠ FMap.empty := by
    intro h
    have atThree := congrArg (fun m : FMap ℕ _ => m.val 3) h
    simp [resumed, Cfg.setThr, Cfg.putTok] at atThree
  obtain ⟨_, π, gh, l, step, _, _, rel, _⟩ := heapAfterReturn
  have mv : Move sem reported emp label cleared emp :=
    Move.cont (by simp [reported, Cfg.putOut]) (join_emp emp) (join_emp emp)
  have clearedOut : cleared.out = FMap.empty := by
    change ((FMap.empty.insert 3 ((), emp)).erase 3 : FMap ℕ (Unit × R)) = FMap.empty
    apply FMap.ext_val
    funext t
    by_cases h : t = 3 <;> simp [h]
  obtain ⟨θ, _, _, x, s, l', move, tail, _, related⟩ :=
    SSA.V0ec8184a.SC.Pool.fwdMoveContOk E fz owns ∅ Rs F id next good laws π [] gh beginRest
      (enlarged D) reported cleared realState.2.2 finalState.2.2 ∅ ∅ 3 () emp none emp l false
      rel fit.1 resume (by simp) mv ⟨emp, fit.2⟩ (Finset.disjoint_empty_left _)
      (fun _ _ _ => Finset.disjoint_empty_right _) (fun _ _ _ _ => trivial) rfl
      (fun _ => alive) (fun _ => clearedOut)
  exact ⟨collect.1, alive, l, s, l', θ, x, step, move, tail, related.st, FwdAt.heapRel laws related⟩

/-- Outside both tables the own entry goes to the phantom at that name.
A lazy-table entry of the same name instead goes to a real table slot. -/
theorem routeEntry :
    FLx.toR ∅ ∅ (.rst (.ent (3 : ℕ))) = .ph 3 ∧
    FLx.toR ∅ {3} (.rst (.ent (3 : ℕ))) = .tbl (.ent 3) := by
  decide

end

end SSA.V30ccd958.SC.Pool.Examples
