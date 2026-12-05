module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Invert

/-! # Proofs: silence, pending requests and inversion with a closed silent set -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open Silmaril.Semantics.NondeterministicTrace
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent pending)

variable {α Φ : Type} [HasTy Φ (Ty α)] {B S : Type} {req : S → Option (CCall α Φ)}
  {K : S → CEvent α Φ → B ⊕ S} {stay : S → S}

/-- **Silent states diverge**: a closed silent set has no finite outcome,
neither a return nor a pending request. -/
theorem iter_silent (hcl : SilentClosed req stay) {x : S} (hx : req x = none) :
    (Silmaril.Elgot.iter (oneStepS req K stay) x).outcomes = ∅ := by
  have hlfp := Tagged.iter_eq_lfp (oneStepS req K stay)
  let k : S → Set (Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) := fun z =>
    {p | req z ≠ none ∧ p ∈ (Silmaril.Elgot.iter (oneStepS req K stay) z).outcomes}
  have hle : k ≤ fun z => (Silmaril.Elgot.iter (oneStepS req K stay) z).outcomes := fun _ _ hp => hp.2
  have hk : Finite.unfoldLoop (Silmaril.Elgot.ExceptT.body (oneStepS req K stay)) k ≤ k := by
    intro z p hp
    cases hz : req z with
    | none =>
      rw [Tagged.unfold_eq_bind] at hp
      simp only [oneStepS, hz, pure_bind, Sum.elim_inr, Tagged.outcomes_ofOutcomes] at hp
      exact absurd (hcl z hz) hp.1
    | some c =>
      refine ⟨by simp [hz], ?_⟩
      have h₁ := (Finite.unfoldLoop (Silmaril.Elgot.ExceptT.body (oneStepS req K stay))).monotone hle z hp
      rw [hlfp, OrderHom.map_lfp] at h₁
      rw [congrFun hlfp z]
      exact h₁
  have hsub := OrderHom.lfp_le _ hk
  rw [← hlfp] at hsub
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  exact (hsub x hp).1 hx

/-- Outcomes from a requesting state. -/
theorem mem_iter_oneStepS {x : S} {c : CCall α Φ} (hc : req x = some c) (r : Except (CCall α Φ) B)
    (w : FreeMonoid (CEvent α Φ)) :
    (r, w) ∈ (Silmaril.Elgot.iter (oneStepS req K stay) x).outcomes ↔
      (r = .error c ∧ w = 1) ∨
        ∃ y v, (r, v) ∈ (Sum.elim pure (Silmaril.Elgot.iter (oneStepS req K stay))
          (K x ⟨c.generator, c.argument, y⟩)).outcomes ∧ w = FreeMonoid.of ⟨c.generator, c.argument, y⟩ * v := by
  rw [congrFun (Silmaril.Elgot.LawfulElgotMonad.fixpoint (oneStepS req K stay)) x]
  simp only [oneStepS, hc, bind_assoc, pure_bind]
  exact mem_pending_bind _ _ r w

/-- **The pending first request, with its operand**, is observed exactly at
requesting states. -/
theorem pending_mem_iff (hcl : SilentClosed req stay) (x : S) (c : CCall α Φ) :
    ((Except.error c, 1) : Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) ∈
        (Silmaril.Elgot.iter (oneStepS req K stay) x).outcomes ↔ req x = some c := by
  cases hx : req x with
  | none =>
    rw [iter_silent hcl hx]
    simp
  | some c' =>
    rw [mem_iter_oneStepS hx]
    constructor
    · rintro (⟨he, -⟩ | ⟨y, v, -, hw⟩)
      · rw [Except.error.inj he]
      · exact absurd hw.symm (of_mul_ne_one _ _)
    · intro h
      cases h
      exact Or.inl ⟨rfl, rfl⟩

/-- An immediate return is never an outcome of the loop. -/
theorem ok_one_not_mem (hcl : SilentClosed req stay) (x : S) (b : B) :
    ((Except.ok b, 1) : Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) ∉
      (Silmaril.Elgot.iter (oneStepS req K stay) x).outcomes := by
  cases hx : req x with
  | none => rw [iter_silent hcl hx]; simp
  | some c =>
    rw [mem_iter_oneStepS hx]
    rintro (⟨he, -⟩ | ⟨y, v, -, hw⟩)
    · cases he
    · exact of_mul_ne_one _ _ hw.symm

/-- **Inversion with silent states.** Equal outcomes at two states give the
same request option. For a request, every reply gives the same exit or
continuation states with equal outcomes. -/
theorem oneStepS_inversion (hcl : SilentClosed req stay) {x x' : S}
    (h : (Silmaril.Elgot.iter (oneStepS req K stay) x).outcomes =
      (Silmaril.Elgot.iter (oneStepS req K stay) x').outcomes) :
    req x = req x' ∧ ∀ c, req x = some c → ∀ y : CVal α Φ (instrTrg (τ := Ty α) c.generator),
      (∃ b, K x ⟨_, c.argument, y⟩ = .inl b ∧ K x' ⟨_, c.argument, y⟩ = .inl b) ∨
        ∃ t t', K x ⟨_, c.argument, y⟩ = .inr t ∧ K x' ⟨_, c.argument, y⟩ = .inr t' ∧
          (Silmaril.Elgot.iter (oneStepS req K stay) t).outcomes =
            (Silmaril.Elgot.iter (oneStepS req K stay) t').outcomes := by
  have hreq : req x = req x' := by
    cases hx : req x with
    | none =>
      cases hx' : req x' with
      | none => rfl
      | some c' =>
        have hp := (pending_mem_iff (K := K) hcl x' c').mpr hx'
        rw [← h, iter_silent hcl hx] at hp
        exact hp.elim
    | some c =>
      have hp := (pending_mem_iff (K := K) hcl x c).mpr hx
      rw [h, pending_mem_iff hcl] at hp
      exact hp.symm
  refine ⟨hreq, fun c hc y => ?_⟩
  have hc' : req x' = some c := hreq ▸ hc
  have side : ∀ {z z' : S}, req z = some c → req z' = some c →
      (Silmaril.Elgot.iter (oneStepS req K stay) z).outcomes =
        (Silmaril.Elgot.iter (oneStepS req K stay) z').outcomes →
      (Sum.elim pure (Silmaril.Elgot.iter (oneStepS req K stay)) (K z ⟨_, c.argument, y⟩)).outcomes ⊆
        (Sum.elim pure (Silmaril.Elgot.iter (oneStepS req K stay)) (K z' ⟨_, c.argument, y⟩)).outcomes := by
    intro z z' hz hz' hzz ⟨r, v⟩ hv
    have hm : (r, FreeMonoid.of ⟨c.generator, c.argument, y⟩ * v) ∈
        (Silmaril.Elgot.iter (oneStepS req K stay) z).outcomes :=
      (mem_iter_oneStepS hz _ _).mpr (Or.inr ⟨y, v, hv, rfl⟩)
    rw [hzz, mem_iter_oneStepS hz'] at hm
    rcases hm with ⟨-, hw⟩ | ⟨y', v', hv', hw⟩
    · exact absurd hw (of_mul_ne_one _ _)
    · obtain ⟨he, rfl⟩ := of_mul_inj hw
      cases he
      exact hv'
  have heq : (Sum.elim pure (Silmaril.Elgot.iter (oneStepS req K stay)) (K x ⟨_, c.argument, y⟩)).outcomes =
      (Sum.elim pure (Silmaril.Elgot.iter (oneStepS req K stay)) (K x' ⟨_, c.argument, y⟩)).outcomes :=
    Set.Subset.antisymm (side hc hc' h) (side hc' hc h.symm)
  rcases hK : K x ⟨_, c.argument, y⟩ with b | t <;> rcases hK' : K x' ⟨_, c.argument, y⟩ with b' | t' <;>
    rw [hK, hK'] at heq <;> simp only [Sum.elim_inl, Sum.elim_inr] at heq
  · have hb : ((Except.ok b, 1) : Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) ∈ (pure b' : CObs α Φ B).outcomes :=
      heq ▸ (rfl : ((Except.ok b, 1) : Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) ∈ (pure b : CObs α Φ B).outcomes)
    rw [mem_pure_iff] at hb
    simp only [Prod.mk.injEq, Except.ok.injEq, and_true] at hb
    exact Or.inl ⟨b, rfl, hb ▸ rfl⟩
  · have hp : ((Except.ok b, 1) : Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) ∈
        (Silmaril.Elgot.iter (oneStepS req K stay) t').outcomes := heq ▸ rfl
    exact absurd hp (ok_one_not_mem hcl t' b)
  · have hp : ((Except.ok b', 1) : Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) ∈
        (Silmaril.Elgot.iter (oneStepS req K stay) t).outcomes := heq ▸ rfl
    exact absurd hp (ok_one_not_mem hcl t b')
  · exact Or.inr ⟨t, t', rfl, rfl, heq⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
