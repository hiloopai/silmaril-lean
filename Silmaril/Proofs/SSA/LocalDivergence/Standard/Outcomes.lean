module

public import Silmaril.SSA.LocalDivergence.Standard.Defs

/-!
# Finite standard instructions

Use the determinacy results in Neel Krishnaswami's Std/Specs.lean
and Ghost/Triples.lean. See NOTICES/KrishnaswamiSSA.
-/

namespace SSA.LocalDivergence.Standard.Proofs
open Nom Pool Ref SSA.Std
variable {A : Type} [DecidableEq A] [Infinite A]

public theorem heap_finite (a : (asig A).Act) (w : Heap A) {O}
    (h : (mach A).step a w = some O) : O.Finite := by
  obtain ⟨k, v⟩ := a
  cases k with
  | read => exact Set.Subsingleton.finite (deterministic_read v w O h)
  | write => exact Set.Subsingleton.finite (deterministic_write v w O h)
  | alloc => exact Set.Subsingleton.finite (deterministic_alloc v w O h)
  | free => exact Set.Subsingleton.finite (deterministic_free v w O h)
  | ch =>
    have h := (SSA.Std.step_ch v w).symm.trans h
    cases Option.some.inj h
    exact Set.Finite.insert _ (Set.finite_singleton _)

private theorem orFault_finite {X : Type} {O Q : Set X} (h : orFault Q = some O)
    (hu : ∀ v ∈ Q, ∃ x, Q = {x}) : O.Finite := by
  unfold orFault at h
  split at h
  · cases h
  · rename_i hn
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hn
    obtain ⟨y, hy⟩ := hu x hx
    rw [← Option.some.inj h, hy]
    exact Set.finite_singleton _

public theorem thread_finite_iff (a : (model A).sig.Act) (w : Heap A) {O}
    (h : (model A).Mt.step a w = some O) : O.Finite ↔ FiniteInhale w a := by
  have ht := Machine.only_mem (a := a) (w := w) (show (model A).Mt.step a w ≠ none by rw [h]; simp)
  obtain ⟨k, v⟩ := a
  cases k with
  | inl k =>
    have h := (mt_step_act (I := model A) k v w).symm.trans h
    exact iff_of_true (heap_finite _ _ h) trivial
  | inr k =>
    cases k with
    | inhale s =>
      have he := Machine.withGhostT_step_inhale (M₀ := (model A).mach) (El := TyDen (model A).base)
        (s := s) v w
      cases Option.some.inj (he.symm.trans h)
      rfl
    | exhale s =>
      have he := Machine.withGhostT_step_exhale (M₀ := (model A).mach) (El := TyDen (model A).base)
        (s := s) (𝓟 := v) ht w
      refine iff_of_true (orFault_finite (he.symm.trans h) ?_) trivial
      rintro _ ⟨_, _, _, hj, hp, _⟩
      exact ⟨_, exhaleSet_eq ht hj hp Heap.w1⟩
    | observe s =>
      have he := Machine.withGhostT_step_observe (M₀ := (model A).mach) (El := TyDen (model A).base)
        (s := s) (𝓟 := v) ht w
      refine iff_of_true (orFault_finite (he.symm.trans h) ?_) trivial
      rintro _ ⟨_, _, _, hj, hp, _⟩
      exact ⟨_, observeSet_eq ht hj hp Heap.w1⟩
    | new =>
      obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) w)
      have he := new_step (I := model A) hl
      cases Option.some.inj (he.symm.trans h)
      exact iff_of_true (Set.finite_singleton _) trivial

public theorem inhale_finite {X : Type} [Nominal A X] {f : Fam A X (Heap A)}
    (hf : {xp : X × Heap A | xp.2 ∈ f.sat xp.1}.Finite) (w : Heap A) :
    (inhaleSet f w).Finite := by
  refine (hf.image (fun xp => Res.mk (supp xp \ supp f) (xp.1, Heap.union w xp.2))).subset ?_
  rintro _ ⟨x, p, wp, hp, hj, _, rfl⟩
  exact ⟨(x, p), hp, by rw [hj.2]⟩

public theorem inhale_emp_finite {Γ : Ctx sig} {B : sig.Ty} [Finite ((model A).ty B)]
    (γ : (model A).env Γ) (w : Heap A) :
    (inhaleSet ((Assn.emp (I := model A) (Γ := B :: Γ)).fam γ) w).Finite := by
  apply inhale_finite
  exact ((Set.toFinite (Set.univ : Set ((model A).ty B))).prod
    (Set.finite_singleton SepAlg.emp)).subset fun _ h => ⟨trivial, h⟩

end SSA.LocalDivergence.Standard.Proofs
