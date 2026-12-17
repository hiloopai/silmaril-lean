module

public import Silmaril.SSA.RunEffects.DetSeq.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Specs.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ErasePool.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

/-!
# Replayability of the standard heap, including ghost observations

Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2* effect clause
at `d3fc7e26a9140566dfc09284fab29b798806d60e`,
`notes/concurrent/invariant-safety.md` §§7.3 and 7.10.
See `docs/ssa/ssa-v2/deterministic-sequencing.md`.
-/

public section
namespace SSA.RunEffects.DetSeq.Proofs

open Nom Pool SepAlg Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

private theorem det_op {f : SSA.Std.SEOpD16} (arg : (SSA.Std.asigD16 A).Arg f)
    {w : Heap A} (ok : (model A).Mt.step ⟨.inl f, arg⟩ w ≠ none)
    (det : (model A).Deterministic f) :
    (model A).Mt.Det (Tree.op (⟨.inl f, arg⟩ : (model A).sig.Act)) {w} := by
  rintro _ rfl g v join
  have pers := Model.mt_persAct (I := model A) SSA.Std.localActD16 Heap.w1 ⟨.inl f, arg⟩
  obtain ⟨O, eq⟩ := Option.ne_none_iff_exists'.mp (pers.safe ok join)
  have step := (mt_step f arg v).symm.trans eq
  obtain ⟨o, mem⟩ := Set.nonempty_iff_ne_empty.mpr
    (fun empty => mt_not_blocked ⟨.inl f, arg⟩ v (eq.trans (congrArg some empty)))
  have uniq : O = {o} := Set.eq_singleton_iff_unique_mem.mpr ⟨mem, fun z hz => det _ _ _ step _ hz _ mem⟩
  exact Machine.oneOut_op (eq.trans (congrArg some uniq))

private theorem flip_step {w w' : Heap A} {B : Finset A} {z : PUnit ⊕ PUnit}
    (act : (model A).Mt.ActStep ⟨.inl SSA.Std.SEOpD16.flip, PUnit.unit⟩ w B z w') :
    w' = w ∧ B = ∅ := by
  obtain ⟨O, eq, mem, sub, _⟩ := act
  have step := (mt_step SSA.Std.SEOpD16.flip PUnit.unit w).symm.trans eq
  rw [SSA.Std.step_flip] at step
  rw [← Option.some.inj step] at mem
  rcases mem with left | right
  all_goals
    obtain ⟨eq', sep⟩ := Res.eq_of_mk_eq_mk_empty ‹_›
    exact ⟨congrArg Prod.snd eq', disjoint_self.mp (sep.mono_right sub)⟩

theorem standard_replayable : Replayable (model A).Mt := by
  intro D a w B z w' ha hw disj step
  have eq := step
  obtain ⟨O, act, mem, sub, fresh⟩ := eq
  have ok : (model A).Mt.step a w ≠ none := act ▸ Option.some_ne_none _
  have st := Machine.step_op_iff.mpr ⟨O, z, act, mem, sub, disj.mono_right ha, fresh, rfl⟩
  have names : supp z ⊆ D ∪ B ∧ supp w' ⊆ D ∪ B := by
    have h := (mt_noInvent a w O act _ mem).trans (Finset.union_subset ha hw)
    rw [Res.supp_mk, supp_prod] at h
    apply Finset.union_subset_iff.mp
    intro i hi
    by_cases hb : i ∈ B
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (h (Finset.mem_sdiff.mpr ⟨hi, hb⟩))
  have old (e : B = ∅) : supp z ⊆ D ∧ supp w' ⊆ D := by
    rwa [e, Finset.union_empty] at names
  have skip (same : w' = w ∧ B = ∅) : B = ∅ ∧ w' = w ∧ supp z ⊆ D :=
    ⟨same.2, same.1, (old same.2).1⟩
  have keep (e : B = ∅) : supp w' ⊆ D ∪ supp z ∧
      ∀ π : FinPerm A, (∀ i ∈ D, π i = i) → π • z = z → ∀ i ∈ supp z, π i = i :=
    ⟨(old e).2.trans Finset.subset_union_left, fun _ fix _ i hi => fix i ((old e).1 hi)⟩
  obtain ⟨f | g, v⟩ := a
  · cases f with
    | flip => exact .inl (skip (flip_step step))
    | read =>
      have h := step_read_iff.mp st
      exact .inl (skip ⟨h.2.2, h.2.1⟩)
    | write =>
      exact .inr ⟨det_op v ok deterministic_write, keep (step_write_iff.mp st).2.1⟩
    | free =>
      exact .inr ⟨det_op v ok deterministic_free, keep (step_free_iff.mp st).2.1⟩
    | alloc =>
      have h := (step_alloc_iff.mp st).1
      change A at z
      refine .inr ⟨det_op v ok deterministic_alloc, ?_, ?_⟩
      · change supp w' ⊆ D ∪ supp (𝔸 := A) z
        change B = {z} at h
        rw [supp_name, ← h]
        exact names.2
      · intro π _ same i hi
        change i ∈ supp (𝔸 := A) z at hi
        rw [supp_name, Finset.mem_singleton] at hi
        change π z = z at same
        exact hi ▸ same
  · exact .inl (skip ((Model.mt_stutters (model A) Heap.w1).same (.inr g) v w B z w' trivial step))

end SSA.RunEffects.DetSeq.Proofs
