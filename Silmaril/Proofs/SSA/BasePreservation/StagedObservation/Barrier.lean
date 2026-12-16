module

public import Silmaril.Proofs.SSA.BasePreservation.StagedObservation.Classification

/-! Neither older test handles the example. A value expansion of the
free instruction cannot make that stage read-only. -/

public section
namespace SSA.BasePreservation.StagedObservation.Proofs.Retain
open Nom Ref SSA.Std BaseStructure Standard Escape SepAlg StagedObservation.Retain AllocationKeys
open Conservativity.Sequential (embed)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {r t : RTm (model N) Γ l .reg}

private theorem unbounded (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    ¬ Footprints.Owned (footprint N k []) ∧ ¬ FixedKeys (footprint N k []) := by
  let x := Classical.choice (inferInstance : Nonempty N)
  let δ : (model N).env [Addr, Addr, Addr] := ((((), x), x), x)
  have beyond : ∀ D : Finset N, ∃ w ∈ (footprint N k []).sat δ, ¬ w.dom ⊆ D := by
    intro D
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert x D)
    obtain ⟨u, j⟩ := pair (k := k) (x := x) (z := y) (fun e => hy (by rw [← e]; exact Finset.mem_insert_self _ _))
    refine ⟨u, ⟨rfl, y, j⟩, fun h => hy (Finset.mem_insert_of_mem (h ?_))⟩
    rw [Heap.join_dom j, Heap.single_dom, Heap.single_dom]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  obtain ⟨w, hw, hn⟩ := beyond (supp δ)
  obtain ⟨u, hu, hm⟩ := beyond w.dom
  exact ⟨fun h => hn ((Heap.dom_subset_supp w).trans (h _ _ hw)), fun h => hm (h _ _ _ hu hw).subset⟩

private theorem read_beta (e : RootBeta.ValueStep r t) (h : Check true r) : Check true t := by
  cases e with
  | arrow s _ => exact Check.subst (t := s) h _
  | value u v =>
    cases u with
    | let_ _ s | prod _ _ s => exact Check.subst (t := s) h _
    | inl => exact h.1.subst _
    | inr => exact h.2.subst _
    | slet => exact v.elim

private theorem writes {v : Tm sig .pure Γ Addr} {s : RTm (model N) (.unit :: Γ) l .reg}
    (e : ChangeExits.Edit (.op .free v s) t) : ¬ Check true t := by
  intro h
  cases e with
  | same | op => cases h.1 rfl
  | contract a => cases a with | value _ c => exact c
  | expand a => cases (read_beta a h).1 rfl

private def Barrier : {Γ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} → RTm (model N) Γ l i → Prop
  | _, _, _, .op _ _ s => Barrier s
  | _, _, _, .observe A Q s =>
      A ≠ .unit ∧ ¬ Footprints.Owned Q ∧ ¬ FixedKeys Q ∧ ∀ u, ChangeExits.Edit s u → ¬ Check true u
  | _, _, _, _ => False

private theorem embedded {i : sig.CTy} (u : LTm sig Γ l i) : ¬ Barrier (embed (model N) u) := by
  induction u <;> simp_all [embed, Barrier]

private theorem blocked {i : sig.CTy} {s : RTm (model N) Γ l i} (e : Barrier s) :
    ¬ ProtectedNames.Check true s ∧ ¬ Check false s := by
  induction s <;> try exact e.elim
  case op a => exact ⟨(a e).1, fun h => (a e).2 h.2⟩
  case observe =>
    exact ⟨fun h => e.2.1 h.1, fun h => h.elim (e.2.2.2 _ (.same _)) (fun a => e.2.2.1 a.1)⟩

private theorem no_head (h : RootBeta.valueHead r) (e : Barrier r) : False := by
  cases r <;> first | exact h | exact e

private theorem persistent (g : ChangeExits.Edit r t) (e : Barrier r) :
    ¬ ProtectedNames.Check true t ∧ ¬ Check false t := by
  induction g <;> try exact e.elim
  case same => exact blocked e
  case contract h =>
    cases h with
    | arrow => exact e.elim
    | value _ u => exact (no_head u e).elim
  case expand h =>
    obtain ⟨u, _, eq⟩ := h.toContract.reflect
    exact (embedded u (eq.symm ▸ e)).elim
  case unit => exact (e.1 rfl).elim
  case alloc a | op a => exact ⟨(a e).1, fun h => (a e).2 h.2⟩
  case observe f _ => exact ⟨fun h => e.2.1 h.1, fun h => h.elim (e.2.2.2 _ f) (fun a => e.2.2.1 a.1)⟩

theorem resists {k : ℕ} {u : RTm (model N) [] (.arr .unit) .reg} (g : ChangeExits.Edit (program N k []) u) :
    ¬ ProtectedNames.Check true u ∧ ¬ Check false u :=
  persistent g ⟨(by intro h; cases h), (unbounded N k).1, (unbounded N k).2, fun _ h => writes h⟩

end SSA.BasePreservation.StagedObservation.Proofs.Retain
