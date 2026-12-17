module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Example.Defs

/-! The old edits leave the label in the stoup let unchanged. In its
observation the pointer may be outside the parameters' support. -/

public section
namespace SSA.BasePreservation.ObservationRelay.Example.Proofs
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {i : sig.CTy} {b : Bool}

private theorem unbounded : ¬ Footprints.Owned ((Coarse.points N (.z : Var [Addr] Addr)).wk (A := .unit)) := by
  intro h
  let x := Classical.choice (inferInstance : Nonempty N)
  let δ : (model N).env [.unit, Addr] := (((), x), ())
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) δ)
  have a : Heap.single x (.name y) ∈ (Coarse.points N (.z : Var [Addr] Addr)).sat δ.1 :=
    (Coarse.points_at _ _ _).mpr ⟨y, by simp only [δ, Model.var]⟩
  apply hy (h δ _ a ?_)
  rw [Heap.supp_single, Val.supp_name]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)

private theorem embedded (t : LTm sig Γ l i) :
    ProtectedNames.Check b (Conservativity.Sequential.embed (model N) t) := by
  induction t <;> simp_all [ProtectedNames.Check, Conservativity.Sequential.embed]

private theorem blocked {r t : RTm (model N) Γ l .reg} (e : ChangeExits.Edit r t) :
    ∀ {k} (s : RTm (model N) Γ l (.lab k)) u, r = .slet s u →
      ¬ ProtectedNames.Check b s → ¬ ProtectedNames.Check b t := by
  intro k s u h no ready
  subst r
  cases e with
  | same | slet => exact no ready.1
  | contract a => cases a with | value _ g => exact g
  | expand a =>
    obtain ⟨v, _, eq⟩ := a.toContract.reflect
    have f := embedded (N := N) (b := b) v
    rw [eq] at f
    exact no f.1

private theorem resists {t : RTm (model N) [] Out .reg} (e : ChangeExits.Edit (code N).c t) :
    ¬ ProtectedNames.Check b t :=
  blocked e _ _ rfl (fun h => unbounded h.2.2.2.1)

theorem remaining : IsolatedCell.Remaining (code N) := by
  refine ⟨fun _ e => resists e, .inr ⟨?_, fun _ e => resists e⟩⟩
  rintro ⟨⟩ _ ⟨y, v, w, _, h, key, _⟩
  rw [(Weakening.result_iff y v w).mp h |>.2] at key
  exact Finset.notMem_empty _ key

theorem escaping : ProducerTest.Escaping (code N) := by
  refine ⟨⟨(), emp, rfl⟩, ?_⟩
  rintro ⟨⟩ _ y v w _ h
  obtain ⟨rfl, rfl⟩ := (Weakening.result_iff y v w).mp h
  change y ∈ supp (𝔸 := N) (Val.name y, (emp : Heap N))
  rw [supp_prod, Val.supp_name]
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

theorem unallocated : ¬ AllocationKeys.Allocated (code N).P (code N).Q := by
  let y := Classical.choice (inferInstance : Nonempty N)
  intro h
  have f : y ∉ supp (𝔸 := N) (() : (model N).env []) := by
    rw [Weakening.empty_support]
    exact Finset.notMem_empty _
  exact Finset.notMem_empty y (h () ⟨emp, rfl⟩ y (.name y) emp f ((Weakening.result_iff y _ _).mpr ⟨rfl, rfl⟩))

theorem ready : Ready (code N) (relay false (code N).c) :=
  .inl ⟨⟨trivial, trivial, trivial, trivial, Or.inr (.direct _), trivial⟩, trivial⟩

end SSA.BasePreservation.ObservationRelay.Example.Proofs
