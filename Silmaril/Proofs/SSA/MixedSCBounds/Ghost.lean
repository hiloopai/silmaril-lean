module

public import Silmaril.SSA.MixedSCBounds.Ghost.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  (F : Type) [Nominal 𝔸 F] {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  (M : Machine 𝔸 (Atomic.asig 𝔸) W) (heap : W → Heap 𝔸)

theorem observing_step {g : GKind I} {a : GKind.Arg 𝔸 El (State 𝔸 F) g}
    {B : Finset 𝔸} {b : GKind.Ret 𝔸 El g} {w w' : W} :
    (observing F El M heap).ActStep ⟨.inr g, a⟩ w B b w' ↔
      B = ∅ ∧ w' = w ∧ reply El g a (heap w, emp) = some b := by
  refine Iff.trans (emit_step (r := (reply El g a (heap w, emp)).map (fun y => (y, w))) rfl) ?_
  constructor
  · rintro ⟨hB, hr⟩
    cases hy : reply El g a (heap w, emp) with
    | none => rw [hy] at hr; cases hr
    | some y =>
      rw [hy] at hr
      cases hr
      exact ⟨hB, rfl, rfl⟩
  · rintro ⟨hB, rfl, hr⟩
    exact ⟨hB, by rw [hr]; rfl⟩

theorem observing_equivariant (he : M.Equivariant)
    (hp : ∀ (π : FinPerm 𝔸) w, heap (π • w) = π • heap w) :
    (observing F El M heap).Equivariant := by
  rintro π ⟨k, a⟩ w
  cases k with
  | inl k => exact he π ⟨k, a⟩ w
  | inr g =>
    change GKind.Arg 𝔸 El (State 𝔸 F) g at a
    have h : (heap (π • w), emp) = π • (heap w, (emp : Cells 𝔸 F)) :=
      Prod.ext (hp π w) (NomSepAlg.smul_emp π).symm
    refine Eq.trans ?_ (emit_smul π ((reply El g a (heap w, emp)).map (fun b => (b, w))))
    change emit (𝔸 := 𝔸) ((reply El g (π • a) (heap (π • w), emp)).map (fun b => (b, π • w))) = _
    rw [h, reply_smul]
    cases reply El g a (heap w, emp) <;> rfl

theorem sc_not_blocked (a : (signature 𝔸 F El).Act) (z : Heap 𝔸) :
    (sc 𝔸 F El).step a z ≠ some ∅ := by
  obtain ⟨k, a⟩ := a
  cases k with
  | inl k => exact strong_not_blocked ⟨k, a⟩ z
  | inr g => exact emit_not_blocked ((reply El g a (z, emp)).map (fun b => (b, z)))

/-- No observable-family premise is needed to compare the two
physical pools. They make precisely the same test. -/
theorem sc_below : Below (sc 𝔸 F El) (pool 𝔸 F El) := by
  constructor
  · intro k a V m hf
    cases k with
    | inl k => exact strong_below.fault k a V m hf
    | inr g =>
      change emit ((reply El g a (physical F m)).map (fun b => (b, erase m))) = none at hf
      have h := ghost_reply El (Atomic.mach 𝔸) (physical F) (auxiliary 𝔸 F) state_w1 g a V m
      cases er : reply El g a (physical F m) with
      | none => exact h.trans (by rw [er]; rfl)
      | some b => rw [er] at hf; cases hf
  · intro k a V m hn B b z hs ha hV hm
    cases k with
    | inl k => exact strong_below.lift k a V m hn B b z hs ha hV hm
    | inr g =>
      obtain ⟨rfl, rfl, hr⟩ := (observing_step F El (strong 𝔸) id).mp hs
      exact ⟨V, m, (ghost_step El _ _ _ state_w1).mpr ⟨rfl, rfl, rfl, hr⟩, rfl⟩

end Silmaril.Proofs.SSA.MixedSCBounds
