module

public import Silmaril.SSA.MixedDerivations.Parts.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F L : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 L]
  {a b p : Atomic.APart 𝔸 F L} {V : RA.View 𝔸} {D : Finset 𝔸} {o : Obs}
  {A B : Set (LPart 𝔸 (State 𝔸 F) L)}

/-- Take the left part of a separating conjunction, keeping the
obligation on the right. Used for handle and lock transfer. -/
theorem take_left (hk : Known D V p) (h : (project p, o) ∈ star A B)
    (ha : ∀ q ∈ A, q.2 = Obs.none) :
    ∃ a b, Join a b p ∧ Known D V a ∧ Known D V b ∧
      (project a, Obs.none) ∈ A ∧ (project b, o) ∈ B := by
  obtain ⟨⟨x, t⟩, ⟨y, u⟩, hx, hy, hj, ho⟩ := h
  obtain ⟨a, b, hab, rfl, rfl, hka, hkb⟩ := split hk hj
  have ht : t = Obs.none := ha _ hx
  have hu : o = u := Obs.join_none_left_iff.mp (ht ▸ ho)
  exact ⟨a, b, hab, hka, hkb, ht ▸ hx, hu.symm ▸ hy⟩

end Silmaril.Proofs.SSA.MixedDerivations
