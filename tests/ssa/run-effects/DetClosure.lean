module

import Silmaril.SSA.RunEffects.DetClosure.Thms

/-!
# Client for Neel Krishnaswami's proposal (F)

A loop discards a named entry, feeds back once, then exits. Compose it
with an arbitrary valid deterministic prefix. The public reservation
can be empty even if the part owns data and the entry carries a name.
-/

namespace SSA.RunEffects.DetClosure.Example

open Nom SepAlg Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N]

private abbrev One := PUnit.{1}
private abbrev State (N : Type) := N ⊕ One

private def round : State N → (thr N).Tr (One ⊕ State N)
  | .inl _ => Tree.ret (.inr (.inr .unit))
  | .inr _ => Tree.ret (.inl .unit)

private theorem round_supported : FunSupports (↑(∅ : Finset N) : Set N) (round (N := N)) := by
  rintro π _ (a | u) <;> rw [round, Tree.smul_ret] <;> rfl

private theorem exit (a : N) : Tree.dagger round (.inl a) = Tree.ret .unit := by
  rw [Tree.dagger_of_silent_step (x₁ := .inr .unit) rfl, Tree.dagger_fix, round, Tree.ret_bind]
  rfl

-- The loop tree is supported by the empty set. Its initial return is not.
example (a : N) : ¬ Supports (↑(∅ : Finset N) : Set N)
    (Tree.ret (.inl a) : (thr N).Tr (State N)) := by
  intro h
  have sub := Machine.supported_ret_subset h
  rw [SSA.supp_inl, supp_name] at sub
  exact Finset.notMem_empty _ (sub (Finset.mem_singleton_self a))

private theorem loop (a : N) (p : Part N (Heap N) (thr N).Fml) :
    DetR (model N).Mt (thr N).sem ∅ (Tree.dagger round (.inl a)) p := by
  have valid (D : Finset N) (x : State N) (r : Part N (Heap N) (thr N).Fml) :
      Pool.ValidRuns (model N).Mt (thr N).sem (fun _ => sumPost Set.univ Set.univ)
        (fun _ => ∅) D (round x) r := by
    cases x <;> exact Pool.ValidRuns.ret (by intro π _; rw [Tree.smul_ret]; rfl)
      (fun _ _ => trivial)
  refine closed.dagger (J := fun _ => Set.univ) round_supported subset_rfl monotone_const
    (fun D x r _ _ _ => valid D x r) ?_ trivial ?_
  · intro D x r _ _ _
    have hv : Pool.ValidRuns (model N).Mt (thr N).sem (fun _ => Set.univ) (fun _ => ∅)
        D (round x) r := (valid D x r).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
    have hr : Pool.RoR (model N).Mt (thr N).sem D (round x) r := by
      cases x <;> exact .inl ⟨_, .refl hv⟩
    exact .thr hr.detR
  · rw [exit a]
    exact Pool.ValidRuns.ret (by intro π _; rw [Tree.smul_ret]) (fun _ _ => trivial)

-- The prefix returns a name. Its continuation is the loop at that name.
-- Unfold the reported single witness, including its private reservation.
example {v : (thr N).Tr N} {p : Part N (Heap N) (thr N).Fml}
    {Mid : Finset N → Set (N × Part N (Heap N) (thr N).Fml)}
    (hv : Pool.ValidRuns (model N).Mt (thr N).sem Mid (fun _ => ∅) ∅ v p)
    (hd : DetR (model N).Mt (thr N).sem ∅ v p) :
    ∃ (s : Finset N) (b : Tree (model N).sig.R One),
      Supports (↑s : Set N) b ∧ (model N).Mt.Det b {p.1} ∧
      Pool.LeRet (model N).Mt (thr N).sem s (v.bind fun a => Tree.dagger round (.inl a)) b.thrF p := by
  have hk : FunSupports (↑(∅ : Finset N) : Set N) (fun a : N => Tree.dagger round (.inl a)) := by
    intro π fix a
    exact round_supported.dagger π fix (.inl a)
  have ok : Pool.ValidRuns (model N).Mt (thr N).sem (fun _ => Set.univ) (fun _ => ∅)
      ∅ (v.bind fun a => Tree.dagger round (.inl a)) p := by
    refine Pool.ValidRuns.bind Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
      mt_equivariant mt_noInvent (thr N).sem_smul hk subset_rfl hv ?_
    intro D a r _ _ _
    rw [exit a]
    exact Pool.ValidRuns.ret (by intro π _; rw [Tree.smul_ret]) (fun _ _ => trivial)
  have h := standard_iff.mp
    (closed.bind hk subset_rfl hv hd (fun _ a r _ _ _ _ => (loop a r).any) ok)
  simpa only [Pool.DetR, Finset.empty_union] using h

end SSA.RunEffects.DetClosure.Example
