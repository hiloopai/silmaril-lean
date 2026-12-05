module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Invert.Defs
public import Silmaril.Semantics.NondeterministicTrace.Thms

/-! # Proofs: first-request and reply-continuation inversion -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open Silmaril.Semantics.NondeterministicTrace
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent pending)

variable {α Φ : Type} [HasTy Φ (Ty α)] {B S : Type}

theorem of_mul_ne_one {E : Type} (e : E) (w : FreeMonoid E) : FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

theorem of_mul_inj {E : Type} {e e' : E} {w w' : FreeMonoid E} (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') :
    e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.cons.injEq] at this
  refine ⟨this.1, ?_⟩
  rw [← FreeMonoid.ofList_toList w, ← FreeMonoid.ofList_toList w', this.2]

theorem mem_pure_iff {X : Type} (a : X) (o : Except (CCall α Φ) X × FreeMonoid (CEvent α Φ)) :
    o ∈ (pure a : CObs α Φ X).outcomes ↔ o = (.ok a, 1) := Iff.rfl

/-- Outcomes of a request bound to a continuation. -/
theorem mem_pending_bind {X : Type} (c : CCall α Φ)
    (k : CVal α Φ (instrTrg (τ := Ty α) c.generator) → CObs α Φ X)
    (r : Except (CCall α Φ) X) (w : FreeMonoid (CEvent α Φ)) :
    (r, w) ∈ (pending c.generator c.argument >>= k).outcomes ↔
      (r = .error c ∧ w = 1) ∨
        ∃ y v, (r, v) ∈ (k y).outcomes ∧ w = FreeMonoid.of ⟨c.generator, c.argument, y⟩ * v := by
  rw [Tagged.mem_bind]
  constructor
  · rintro (⟨t, rfl, ht⟩ | ⟨a, u, v, hu, hv, rfl⟩)
    · rcases ht with ht | ⟨y, hy⟩
      · simp only [Prod.mk.injEq, Except.error.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact Or.inl ⟨rfl, rfl⟩
      · simp at hy
    · rcases hu with hu | ⟨y, hy⟩
      · simp at hu
      · simp only [Prod.mk.injEq, Except.ok.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        exact Or.inr ⟨_, v, hv, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨y, v, hv, rfl⟩)
    · exact Or.inl ⟨c, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨y, _, v, Or.inr ⟨y, rfl⟩, hv, rfl⟩

variable {req : S → CCall α Φ} {K : S → CEvent α Φ → B ⊕ S}

/-- Outcomes of a one-request loop: the pending first request, or a reply
followed by the continuation's outcomes. -/
theorem mem_iter_oneStep_proof {x : S} {c : CCall α Φ} (hc : req x = c) (r : Except (CCall α Φ) B)
    (w : FreeMonoid (CEvent α Φ)) :
    (r, w) ∈ (Silmaril.Elgot.iter (oneStep req K) x).outcomes ↔
      (r = .error c ∧ w = 1) ∨
        ∃ y v, (r, v) ∈ (Sum.elim pure (Silmaril.Elgot.iter (oneStep req K))
          (K x ⟨c.generator, c.argument, y⟩)).outcomes ∧ w = FreeMonoid.of ⟨c.generator, c.argument, y⟩ * v := by
  subst hc
  rw [congrFun (Silmaril.Elgot.LawfulElgotMonad.fixpoint (oneStep req K)) x]
  simp only [oneStep, bind_assoc, pure_bind]
  exact mem_pending_bind _ _ r w

/-- **Inversion.** Equal outcomes of a one-request loop at two states give
the same first request and, for every reply, the same exit or continuation
states with equal outcomes. -/
theorem oneStep_inversion_proof {x x' : S}
    (h : (Silmaril.Elgot.iter (oneStep req K) x).outcomes = (Silmaril.Elgot.iter (oneStep req K) x').outcomes) :
    req x = req x' ∧ ∀ y : CVal α Φ (instrTrg (τ := Ty α) (req x).generator),
      (∃ b, K x ⟨_, (req x).argument, y⟩ = .inl b ∧ K x' ⟨_, (req x).argument, y⟩ = .inl b) ∨
        ∃ t t', K x ⟨_, (req x).argument, y⟩ = .inr t ∧ K x' ⟨_, (req x).argument, y⟩ = .inr t' ∧
          (Silmaril.Elgot.iter (oneStep req K) t).outcomes = (Silmaril.Elgot.iter (oneStep req K) t').outcomes := by
  -- the first request
  have hpend : ∀ z : S, (Except.error (req z), (1 : FreeMonoid (CEvent α Φ))) ∈
      (Silmaril.Elgot.iter (oneStep req K) z).outcomes := fun z =>
    (mem_iter_oneStep_proof rfl _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  have hreq : req x = req x' := by
    have hx := hpend x
    rw [h, mem_iter_oneStep_proof rfl] at hx
    rcases hx with ⟨he, -⟩ | ⟨y, v, -, hw⟩
    · exact Except.error.inj he
    · exact absurd hw.symm (of_mul_ne_one _ _)
  refine ⟨hreq, fun y => ?_⟩
  -- the continuations at the reply `y` have equal outcomes
  have side : ∀ {z z' : S}, req z = req x → req z' = req x →
      (Silmaril.Elgot.iter (oneStep req K) z).outcomes = (Silmaril.Elgot.iter (oneStep req K) z').outcomes →
      (Sum.elim pure (Silmaril.Elgot.iter (oneStep req K)) (K z ⟨_, (req x).argument, y⟩)).outcomes ⊆
        (Sum.elim pure (Silmaril.Elgot.iter (oneStep req K)) (K z' ⟨_, (req x).argument, y⟩)).outcomes := by
    intro z z' hz hz' hzz ⟨r, v⟩ hv
    have hm : (r, FreeMonoid.of ⟨(req x).generator, (req x).argument, y⟩ * v) ∈
        (Silmaril.Elgot.iter (oneStep req K) z).outcomes :=
      (mem_iter_oneStep_proof hz _ _).mpr (Or.inr ⟨y, v, hv, rfl⟩)
    rw [hzz, mem_iter_oneStep_proof hz'] at hm
    rcases hm with ⟨-, hw⟩ | ⟨y', v', hv', hw⟩
    · exact absurd hw (of_mul_ne_one _ _)
    · obtain ⟨he, rfl⟩ := of_mul_inj hw
      cases he
      exact hv'
  have hc : (Sum.elim pure (Silmaril.Elgot.iter (oneStep req K)) (K x ⟨_, (req x).argument, y⟩)).outcomes =
      (Sum.elim pure (Silmaril.Elgot.iter (oneStep req K)) (K x' ⟨_, (req x).argument, y⟩)).outcomes :=
    Set.Subset.antisymm (side rfl hreq.symm h) (side hreq.symm rfl h.symm)
  rcases hK : K x ⟨_, (req x).argument, y⟩ with b | t <;> rcases hK' : K x' ⟨_, (req x).argument, y⟩ with b' | t' <;>
    rw [hK, hK'] at hc <;> simp only [Sum.elim_inl, Sum.elim_inr] at hc
  · have hb : ((Except.ok b, 1) : Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) ∈ (pure b' : CObs α Φ B).outcomes :=
      hc ▸ (rfl : ((Except.ok b, 1) : Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) ∈ (pure b : CObs α Φ B).outcomes)
    rw [mem_pure_iff] at hb
    simp only [Prod.mk.injEq, Except.ok.injEq, and_true] at hb
    exact Or.inl ⟨b, rfl, hb ▸ rfl⟩
  · have hp := hpend t'
    rw [← hc, mem_pure_iff] at hp
    simp at hp
  · have hp := hpend t
    rw [hc, mem_pure_iff] at hp
    simp at hp
  · exact Or.inr ⟨t, t', rfl, rfl, hc⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
