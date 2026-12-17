module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Loop.Defs

/-!
# Comparing the contact test with name preservation

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

theorem recurs_mono {V : Set (A × Part 𝔸 W Fml)} (bad : Recurs M sem J sd c τ) (sub : J ⊆ V) :
    Recurs M sem V sd c τ := by
  obtain ⟨E, _, D, T, t, a, p, o, q, hd, hx, st, fit, n, h⟩ := bad
  refine ⟨E, inferInstance, D, T, t, a, p, o, q, hd, sub hx, st, fit, n, fun m hm => ?_⟩
  obtain ⟨v, z, U, b, x, r, reach, flag, live, out, mem, more⟩ := h m hm
  exact ⟨v, z, U, b, x, r, reach, flag, live, out, sub mem, more⟩

theorem not_recurs_of_keepsNames (h : KeepsNames sd J τ) : ¬ Recurs M sem J sd c τ := by
  rintro ⟨E, _, D, T, t, a, p, o, q, hd, _, _, _, n, occurs⟩
  obtain ⟨v, z, U, b, x, r, _, _, _, _, hx, _, _, yes, du, _, _, _, _, blocked⟩ := occurs n le_rfl
  obtain ⟨i, mem, _⟩ := exposed_of_blocked yes blocked
  obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp mem
  have su := Finset.subset_union_left.trans (hd.trans du)
  exact outside (Finset.union_subset_union_left (Finset.union_subset_union_left su) (h x r hx inside))

end Proofs
end SSA.Pool.UniformSwap.Contact
