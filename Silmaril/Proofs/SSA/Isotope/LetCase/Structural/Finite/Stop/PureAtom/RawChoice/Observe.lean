module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

/-! # Proofs for typed finite histories of raw interaction trees -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Isotope.Semantics (encodeValue encodeValue_injective)
open Silmaril.Elgot.ITree (Tree vis)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

variable {α Φ : Type} [HasTy Φ (Ty α)]

set_option backward.isDefEq.respectTransparency false

/-- Equal visible call steps have the same instruction, argument and
continuation. -/
theorem vis_call_inj {A : Type} {B : Type} {f f' : Φ} {x x' : _root_.Silmaril.Isotope.Value A}
    {k k' : _root_.Silmaril.Isotope.Value A → Tree (Event Φ A) B}
    (h : vis (Event.call f x) k = vis (Event.call f' x') k') : f = f' ∧ x = x' ∧ k = k' := by
  have h1 := congrArg (fun t : Tree (Event Φ A) B => t.observe 1) h
  change Part.some _ = Part.some _ at h1
  have h2 := Part.some_injective h1
  cases h2
  exact ⟨rfl, rfl, (Silmaril.Elgot.ITree.vis_inj _ _ _).mp h⟩

theorem obs_pure_iff_proof {A : Ty α} (v : CVal α Φ A) (o : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) :
    TObs A (pure (encodeValue _ A v) : Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))) o ↔
      o = (.ok v, 1) := by
  constructor
  · intro h
    cases h with
    | ret v' e =>
      have := encodeValue_injective _ _ (Silmaril.Elgot.ITree.ret_inj.mp e)
      rw [this]
    | pend f a k e => exact absurd e (Silmaril.Elgot.ITree.ret_ne_vis _ _ _)
    | step f a k y e _ => exact absurd e (Silmaril.Elgot.ITree.ret_ne_vis _ _ _)
  · rintro rfl
    exact .ret v rfl

theorem obs_vis_iff_proof {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ)
    (o : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) :
    TObs A (vis (Event.call f (encodeValue _ _ a)) k) o ↔
      o = (.error ⟨f, a⟩, 1) ∨
        ∃ (y : CVal α Φ (instrTrg (τ := Ty α) f)) (r : Except (CCall α Φ) (CVal α Φ A))
          (w : FreeMonoid (CEvent α Φ)), TObs A (k (encodeValue _ _ y)) (r, w) ∧
          o = (r, FreeMonoid.of ⟨f, a, y⟩ * w) := by
  constructor
  · intro h
    cases h with
    | ret v e => exact absurd e.symm (Silmaril.Elgot.ITree.ret_ne_vis _ _ _)
    | pend f' a' k' e =>
      obtain ⟨rfl, hx, -⟩ := vis_call_inj e
      have := encodeValue_injective _ _ hx
      subst this
      exact .inl rfl
    | step f' a' k' y e hy =>
      obtain ⟨rfl, hx, rfl⟩ := vis_call_inj e
      have := encodeValue_injective _ _ hx
      subst this
      exact .inr ⟨y, _, _, hy, rfl⟩
  · rintro (rfl | ⟨y, r, w, hy, rfl⟩)
    · exact .pend f a k rfl
    · exact .step f a k y rfl hy

/-- **A request, then a continuation.** If every typed reply's continuation
has the histories of `g` at that reply, the request bound to it has the
histories of `pending f a >>= g`: the pending call with the empty history,
or a typed reply prefixed to a history of `g`. -/
theorem obs_request_bind_proof {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ)
    (g : CVal α Φ (instrTrg (τ := Ty α) f) → CObs α Φ (CVal α Φ A))
    (hk : ∀ y, obs A (k (encodeValue _ _ y)) = (g y).outcomes) :
    obs A (vis (Event.call f (encodeValue _ _ a)) k) = (pending f a >>= g).outcomes := by
  ext ⟨r, w⟩
  change TObs A _ (r, w) ↔ _
  rw [obs_vis_iff_proof, Tagged.mem_bind]
  simp only [pending, Tagged.outcomes_ofOutcomes, Set.mem_insert_iff, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨y, r', w', hy, rfl, rfl⟩)
    · exact .inl ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
    · refine .inr ⟨y, _, w', .inr ⟨y, rfl, rfl⟩, ?_, rfl⟩
      have := hk y
      rw [← this]
      exact hy
  · rintro (⟨t, rfl, (⟨ht, rfl⟩ | ⟨y, hy, -⟩)⟩ | ⟨b, u, v, (⟨hb, -⟩ | ⟨y, hy₁, rfl⟩), hv, rfl⟩)
    · cases ht
      exact .inl ⟨rfl, rfl⟩
    · cases hy
    · cases hb
    · cases hy₁
      refine .inr ⟨b, r, v, ?_, rfl, rfl⟩
      have := hk b
      change (r, v) ∈ obs A _
      rw [this]
      exact hv

/-- A single request has the histories of `pending`. -/
theorem obs_request_proof {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f)) :
    obs (instrTrg (τ := Ty α) f) (vis (Event.call f (encodeValue _ _ a)) pure) = (pending f a).outcomes := by
  have h := obs_request_bind_proof (A := instrTrg (τ := Ty α) f) a pure pure (fun y => by
    ext o
    change TObs _ _ o ↔ _
    rw [obs_pure_iff_proof]
    simp only [Tagged.outcomes]
    rfl)
  rwa [bind_pure] at h

section Primitive

variable {ε : Type} [HasEff Φ ε] {pe : ε} {ch : Choice α Φ} {f : Φ}

/-- **Effectful step.** A call of the raw choice primitive bound to a
continuation has the histories of the choice model's pending call bound to
the matching typed continuation. -/
theorem obs_prim_effectful_bind_proof {A : Ty α} (hf : ¬ IsPure pe f) (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))
    (g : CVal α Φ (instrTrg (τ := Ty α) f) → CObs α Φ (CVal α Φ A))
    (hk : ∀ y, obs A (k (encodeValue _ _ y)) = (g y).outcomes) :
    obs A ((choicePrimitive pe ch f (encodeValue _ _ a) >>= k :
      Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))) =
        ((choiceModel pe ch).eval f a >>= g).outcomes := by
  obtain ⟨he, hp⟩ := prim_effectful_proof (ch := ch) hf a
  rw [he, hp, Silmaril.Elgot.ITree.vis_bind]
  simp only [pure_bind]
  exact obs_request_bind_proof a k g hk

/-- **Declared-pure step.** Under a total choice, a declared-pure call bound
to a continuation has the histories of the continuation at the choice
model's answer. -/
theorem obs_prim_pure_bind_proof {A : Ty α} (htot : ChoiceTotal pe ch) (hf : IsPure pe f)
    (a : CVal α Φ (instrSrc (τ := Ty α) f)) (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))
    (g : CVal α Φ (instrTrg (τ := Ty α) f) → CObs α Φ (CVal α Φ A))
    (hk : ∀ y, obs A (k (encodeValue _ _ y)) = (g y).outcomes) :
    obs A ((choicePrimitive pe ch f (encodeValue _ _ a) >>= k :
      Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))) =
        ((choiceModel pe ch).eval f a >>= g).outcomes := by
  obtain ⟨V, he, hp⟩ := prim_pure_proof htot hf a
  rw [he, hp, pure_bind, pure_bind]
  exact hk V

end Primitive

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
