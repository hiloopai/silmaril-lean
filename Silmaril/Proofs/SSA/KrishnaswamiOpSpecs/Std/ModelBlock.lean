module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Model.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ModelBlock.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_read_not_blocked (l : 𝔸) (w : Heap 𝔸) : (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w ≠ some ∅ := by
  intro e
  have e' := (step_readD16 l w).symm.trans e
  cases hv : w.val l with
  | none =>
    rw [hv] at e'
    exact Option.some_ne_none _ e'.symm
  | some x =>
    rw [hv] at e'
    exact Set.singleton_ne_empty _ (Option.some.inj e')

theorem proof_write_not_blocked (l : 𝔸) (v : Val 𝔸) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w ≠ some ∅ := by
  intro e
  have e' := (step_writeD16 l v w).symm.trans e
  split_ifs at e'
  exact Set.singleton_ne_empty _ (Option.some.inj e')

theorem proof_alloc_not_blocked (v : Val 𝔸) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ w ≠ some ∅ := by
  intro e
  have e' := Option.some.inj ((step_allocD16 v w).symm.trans e)
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w ∪ supp (𝔸 := 𝔸) v)
  rw [Finset.mem_union, not_or] at hl
  exact Set.eq_empty_iff_forall_notMem.1 e' (Res.mk {l} (l, w.set l v)) ⟨l, hl.1, hl.2, rfl⟩

theorem proof_free_not_blocked (l : 𝔸) (w : Heap 𝔸) : (machD16 𝔸).step ⟨SEOpD16.free, l⟩ w ≠ some ∅ := by
  intro e
  have e' := (step_freeD16 l w).symm.trans e
  split_ifs at e'
  exact Set.singleton_ne_empty _ (Option.some.inj e')

theorem proof_flip_not_blocked (t : PUnit) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.flip, t⟩ w ≠ some ∅ := by
  intro e
  have e' := Option.some.inj ((step_flip t w).symm.trans e)
  exact Set.eq_empty_iff_forall_notMem.1 e' (Res.mk ∅ (Sum.inl PUnit.unit, w)) (Or.inl rfl)

theorem proof_not_blocked (a : (asigD16 𝔸).Act) (w : Heap 𝔸) : (machD16 𝔸).step a w ≠ some ∅ := by
  obtain ⟨k, v⟩ := a
  cases k with
  | read => exact proof_read_not_blocked (𝔸 := 𝔸) v w
  | write => exact proof_write_not_blocked v.1 v.2 w
  | alloc => exact proof_alloc_not_blocked v w
  | free => exact proof_free_not_blocked (𝔸 := 𝔸) v w
  | flip => exact proof_flip_not_blocked v w

end SC.Std

end SSA.Designated
