module

public import Silmaril.Proofs.SSA.BasePreservation.AllocationKeys.Example

/-! The example really belongs to the isolated class left by
`IsolatedCell.Remaining`. In particular no disjoint typed edit
eliminates its unbounded footprint. -/

public section
namespace SSA.BasePreservation.AllocationKeys.Proofs.Overwrite
open Ref SSA.Std Nom BaseStructure Standard Escape AllocationKeys.Overwrite Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

private theorem unbounded (x : N) : ¬ Footprints.Owned (footprint N [Addr]) := by
  intro h
  let γ : (model N).env [Addr] := ((), x)
  let δ : (model N).env [Addr, Addr, Addr] := ((γ, x), x)
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) δ)
  have k := h δ _ ((mem N γ x x _).mpr ⟨rfl, .name y, rfl⟩)
  rw [Heap.supp_single, Val.supp_name] at k
  exact hy (k (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))

private theorem embedded {i : sig.CTy} (u : LTm sig Γ l i) : HeapCode (embed (model N) u) := by
  induction u <;> simp_all [embed, HeapCode]

private def Barrier : {Γ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} → RTm (model N) Γ l i → Prop
  | _, _, _, .op _ _ r | _, _, _, .inhale _ _ r => Barrier r
  | _, _, _, .observe A P _ => A ≠ .unit ∧ ¬ Footprints.Owned P
  | _, _, _, _ => False

private theorem blocked {i : sig.CTy} {r : RTm (model N) Γ l i} (e : Barrier r) :
    ¬ HeapCode r ∧ ¬ ProtectedNames.Check true r := by
  induction r <;> try exact e.elim
  case op a => exact a e
  case inhale => exact ⟨id, fun h => Bool.noConfusion h.1⟩
  case observe => exact ⟨id, fun h => e.2 h.1⟩

private theorem no_head {r : RTm (model N) Γ l .reg} (h : RootBeta.valueHead r) (e : Barrier r) : False := by
  cases r <;> first | exact h | exact e

private theorem persistent {r t : RTm (model N) Γ l .reg} (f : ChangeExits.Edit r t) :
    Barrier r → ¬ ProtectedNames.Check true t := by
  induction f <;> intro e h
  all_goals try exact e
  case same => exact (blocked e).2 h
  case contract s =>
    cases s with
    | arrow => exact e
    | value _ u => exact no_head u e
  case expand s =>
    obtain ⟨u, _, eq⟩ := s.toContract.reflect
    exact (blocked e).1 (eq ▸ embedded u)
  case unit => exact e.1 rfl
  case pick a => exact a e h
  case alloc a => exact a e h
  case op a => exact a e h
  case inhale => exact Bool.noConfusion h.1
  case observe => exact e.2 h.1

theorem remaining (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) : IsolatedCell.Remaining (code N k) := by
  refine ⟨fun _ f => persistent f ?_, .inl (fun γ _ => hidden N k γ)⟩
  exact ⟨(by intro h; cases h), unbounded (Classical.choice (inferInstance : Nonempty N))⟩

end SSA.BasePreservation.AllocationKeys.Proofs.Overwrite
