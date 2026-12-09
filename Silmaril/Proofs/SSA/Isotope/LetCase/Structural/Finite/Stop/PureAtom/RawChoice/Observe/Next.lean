module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Thms

/-! # Proofs: first-exchange and next-pending inversion of typed histories -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Isotope.Semantics (encodeValue)
open Silmaril.Elgot.ITree (Tree vis)

variable {α Φ : Type} [HasTy Φ (Ty α)]

theorem of_mul_ne_one (e : CEvent α Φ) (w : FreeMonoid (CEvent α Φ)) : FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

theorem of_mul_inj {e e' : CEvent α Φ} {w w' : FreeMonoid (CEvent α Φ)}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have h' := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.cons.injEq] at h'
  exact ⟨h'.1, by simpa using congrArg FreeMonoid.ofList h'.2⟩

theorem event_reply_inj {f : Φ} {a : CVal α Φ (instrSrc (τ := Ty α) f)} {y y' : CVal α Φ (instrTrg (τ := Ty α) f)}
    (h : (⟨f, a, y⟩ : CEvent α Φ) = ⟨f, a, y'⟩) : y = y' := by
  cases h
  rfl

theorem obs_vis_pending_iff_proof {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (c : CCall α Φ) :
    ((.error c, 1) : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) ∈
        obs A (vis (Event.call f (encodeValue _ _ a)) k) ↔ c = ⟨f, a⟩ := by
  show TObs A _ _ ↔ _
  rw [obs_vis_iff]
  constructor
  · rintro (h | ⟨y, r, w, -, h⟩)
    · simp only [Prod.mk.injEq, Except.error.injEq, and_true] at h
      exact h
    · exact absurd (congrArg Prod.snd h).symm (of_mul_ne_one _ _)
  · intro h
    exact Or.inl (by rw [h])

theorem obs_vis_next_iff_proof {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (y : CVal α Φ (instrTrg (τ := Ty α) f))
    (r : Except (CCall α Φ) (CVal α Φ A)) (w : FreeMonoid (CEvent α Φ)) :
    (r, FreeMonoid.of ⟨f, a, y⟩ * w) ∈ obs A (vis (Event.call f (encodeValue _ _ a)) k) ↔
      (r, w) ∈ obs A (k (encodeValue _ _ y)) := by
  show TObs A _ _ ↔ TObs A _ _
  rw [obs_vis_iff]
  constructor
  · rintro (h | ⟨y', r', w', hm, h⟩)
    · exact absurd (congrArg Prod.snd h) (of_mul_ne_one _ _)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨hr, hw⟩ := h
      obtain ⟨he, hw'⟩ := of_mul_inj hw
      cases event_reply_inj he
      rw [hr, hw']
      exact hm
  · intro hm
    exact Or.inr ⟨y, r, w, hm, rfl⟩

theorem obs_vis_next_pending_iff_proof {A : Ty α} {f g : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (y : CVal α Φ (instrTrg (τ := Ty α) f))
    (b : CVal α Φ (instrSrc (τ := Ty α) g)) (k₂ : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ)
    (hk : k (encodeValue _ _ y) = vis (Event.call g (encodeValue _ _ b)) k₂) (c : CCall α Φ) :
    ((.error c, FreeMonoid.of ⟨f, a, y⟩) : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) ∈
        obs A (vis (Event.call f (encodeValue _ _ a)) k) ↔ c = ⟨g, b⟩ := by
  have e := obs_vis_next_iff_proof (A := A) a k y (.error c) 1
  rw [mul_one] at e
  rw [e, hk, obs_vis_pending_iff_proof]

theorem obs_ne_of_next_pending_proof {A : Ty α} {f g g' : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k k' : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (y : CVal α Φ (instrTrg (τ := Ty α) f))
    (b : CVal α Φ (instrSrc (τ := Ty α) g)) (b' : CVal α Φ (instrSrc (τ := Ty α) g'))
    (k₂ k₂' : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ)
    (hk : k (encodeValue _ _ y) = vis (Event.call g (encodeValue _ _ b)) k₂)
    (hk' : k' (encodeValue _ _ y) = vis (Event.call g' (encodeValue _ _ b')) k₂')
    (hne : (⟨g, b⟩ : CCall α Φ) ≠ ⟨g', b'⟩) :
    obs A (vis (Event.call f (encodeValue _ _ a)) k) ≠ obs A (vis (Event.call f (encodeValue _ _ a)) k') := by
  intro h
  have m := (obs_vis_next_pending_iff_proof (A := A) a k y b k₂ hk ⟨g, b⟩).mpr rfl
  rw [h, obs_vis_next_pending_iff_proof a k' y b' k₂' hk'] at m
  exact hne m

theorem obs_ne_of_next_ret_proof {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k k' : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (y : CVal α Φ (instrTrg (τ := Ty α) f))
    (v v' : CVal α Φ A) (hk : k (encodeValue _ _ y) = pure (encodeValue _ A v))
    (hk' : k' (encodeValue _ _ y) = pure (encodeValue _ A v')) (hne : v ≠ v') :
    obs A (vis (Event.call f (encodeValue _ _ a)) k) ≠ obs A (vis (Event.call f (encodeValue _ _ a)) k') := by
  intro h
  have hm : ((.ok v, FreeMonoid.of ⟨f, a, y⟩ * 1) : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) ∈
      obs A (vis (Event.call f (encodeValue _ _ a)) k) := by
    rw [obs_vis_next_iff_proof a k y, hk]
    exact (obs_pure_iff v _).mpr rfl
  rw [h, obs_vis_next_iff_proof a k' y, hk'] at hm
  have e := (obs_pure_iff v' _).mp hm
  simp only [Prod.mk.injEq, Except.ok.injEq] at e
  exact hne e.1

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
