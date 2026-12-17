module

public import Silmaril.Proofs.SSA.CASCounterTermination.Heap
public import Silmaril.Proofs.SSA.CASCounterTermination.Logs

/-! Infinite executions of the original pool program with weaker CAS.
The only thread acts at every step. -/

public section
namespace SSA.CASCounterTermination.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {M : Machine A (Atomic.asig A) W} {σ τ : St A (Atomic.asig A) (Val A)}
    {w u : W} {B : Finset A}

private theorem prepend_div (s : M.PoolStep σ w B τ u) (div : M.PoolDiverges τ u) :
    M.PoolDiverges σ w := by
  obtain ⟨D, h, next⟩ := div
  refine ⟨fun r g => (r = σ ∧ g = w) ∨ D r g, .inl ⟨rfl, rfl⟩, ?_⟩
  rintro r g (⟨rfl, rfl⟩ | hd)
  · exact .inr ⟨_, _, _, s, .inr h⟩
  · obtain bot | ⟨_, _, _, step, cont⟩ := next _ _ hd
    · exact .inl bot
    · exact .inr ⟨_, _, _, step, .inr cont⟩

private theorem cycle (s : M.PoolStep σ w ∅ τ w) (back : M.PoolStep τ w ∅ σ w) :
    M.PoolDiverges σ w := by
  refine ⟨fun r g => g = w ∧ (r = σ ∨ r = τ), ⟨rfl, .inl rfl⟩, ?_⟩
  rintro r g ⟨rfl, rfl | rfl⟩
  · exact .inr ⟨_, _, _, s, rfl, .inr rfl⟩
  · exact .inr ⟨_, _, _, back, rfl, .inl rfl⟩

theorem weak_diverges (h : Heap A) : (weak A).PoolDiverges (St.init (program A)) h := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) h)
  refine prepend_div (new_step ((weak_moves h).alloc.2 ⟨rfl, hl, rfl⟩)) ?_
  let g := h.set l (.num 0)
  have here : g.val l = some (.num 0) := by simp [g, Heap.set_val]
  have fail : (weak A).ActStep ⟨.inr .cas, (l, .num 0, .num 1)⟩ g ∅ (.inl (.num 0)) g :=
    (weak_cas here).2 (.inr ⟨rfl, rfl, rfl⟩)
  have step := compare_step (first_supp l) (first_eq l (.num 0)) fail
  exact cycle step step

theorem flat_diverges (w : Logs A) : (flat A).PoolDiverges (St.init (program A)) w := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) w)
  have h := flat_moves w
  refine prepend_div (new_step (h.alloc.2 ⟨rfl, hl, rfl⟩)) ?_
  refine prepend_div (compare_step (first_supp l) (first_eq l (.num 0)) (h.hit l 0)) ?_
  let g := w.insert l ⟨trail 1⟩
  have here : g.val l = some ⟨trail 1⟩ := FMap.val_insert_self ..
  have stale : (flat A).ActStep ⟨.inr .cas, (l, .num 1, .num 2)⟩ g ∅ (.inl (.num 0)) g :=
    (flat_cas here).2 ⟨rfl, .inl ⟨.num 0, List.mem_cons_of_mem _ List.mem_cons_self, by simp, rfl⟩⟩
  have forward := compare_step (loop_supp l _) (loop_eq l (.num 0)) (h.miss l)
  have back := compare_step (loop_supp l _) (loop_eq l (.num 1)) stale
  exact cycle forward back

end SSA.CASCounterTermination.Proofs
