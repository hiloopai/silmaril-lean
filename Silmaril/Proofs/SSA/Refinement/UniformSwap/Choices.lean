module

public import Silmaril.SSA.LocalDivergence.Outcomes.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaAx.Thms

/-!
# Finite branching for the designated standard machine

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std

open _root_.SSA.Ref _root_.SSA.Std
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

namespace Proofs

private theorem base_choices (a : (asigD16 A).Act) (w : Heap A) {O}
    (hs : (machD16 A).step a w = some O) : O.Finite := by
  obtain ⟨k, v⟩ := a
  cases k with
  | read => exact Set.Subsingleton.finite (deterministic_readD16 v w O hs)
  | write => exact Set.Subsingleton.finite (deterministic_writeD16 v w O hs)
  | alloc => exact Set.Subsingleton.finite (deterministic_allocD16 v w O hs)
  | free => exact Set.Subsingleton.finite (deterministic_freeD16 v w O hs)
  | flip =>
    cases Option.some.inj ((_root_.SSA.Std.step_flip v w).symm.trans hs)
    exact Set.Finite.insert _ (Set.finite_singleton _)

theorem thread_choices (a : (model A).sig.Act) (w : Heap A) {O}
    (hs : (model A).Mt.step a w = some O) : O.Finite := by
  have ht := Machine.only_mem (a := a) (w := w) (show (model A).Mt.step a w ≠ none by rw [hs]; simp)
  obtain ⟨k, v⟩ := a
  cases k with
  | inl k => exact base_choices _ _ ((Designated.Ref.mt_step_act (I := model A) k v w).symm.trans hs)
  | inr k =>
    cases k with
    | inhale _ | exhale _ | new => exact ht.elim
    | observe s =>
      have he := Machine.withGhostT_step_observeD16 (M₀ := (model A).mach) (El := TyDen (model A).base)
        (s := s) (𝓟 := v) ht w
      have ho := he.symm.trans hs
      unfold orFault at ho
      split at ho
      · cases ho
      · rename_i hn
        obtain ⟨_, _, _, _, hj, hp, _⟩ := Set.nonempty_iff_ne_empty.mpr hn
        rw [← Option.some.inj ho, observeSet_eq ht hj hp Heap.w1]
        exact Set.finite_singleton _

end Proofs

end SSA.Designated.SC.Std
