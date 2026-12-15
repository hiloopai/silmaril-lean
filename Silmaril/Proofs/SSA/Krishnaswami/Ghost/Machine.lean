module

public import Silmaril.SSA.Krishnaswami.Ghost.Step.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Machine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

theorem proof_withGhost_equivariant (h₀ : M₀.Equivariant) : (M₀.withGhost El).Equivariant := by
  rintro π ⟨k, v⟩ w
  cases k with
  | inl k => exact h₀ π ⟨k, v⟩ w
  | inr k =>
    cases k with
    | inhale s => exact congrArg some (inhaleSet_equivariant (A := El s) π v w).symm
    | exhale s =>
      have h1 := orFault_image (π • ·) (exhaleSet (A := El s) v w)
      have h2 := exhaleSet_equivariant (A := El s) π v w
      exact (congrArg orFault h2).symm.trans h1
    | observe s =>
      have h1 := orFault_image (π • ·) (observeSet (A := El s) v w)
      have h2 := observeSet_equivariant (A := El s) π v w
      exact (congrArg orFault h2).symm.trans h1
    | new => exact congrArg some (newSet_equivariant (𝔸 := 𝔸) π w).symm

theorem proof_withGhost_noInvent (h₀ : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhost El).NoInvent := by
  rintro ⟨k, v⟩ w O hstep o ho
  rw [ActSig.supp_act]
  cases k with
  | inl k =>
    have := h₀ ⟨k, v⟩ w O hstep o ho
    rwa [ActSig.supp_act] at this
  | inr k =>
    cases k with
    | inhale s =>
      obtain rfl : inhaleSet (A := El s) v w = O := Option.some.inj hstep
      exact inhaleSet_supp (A := El s) ho
    | exhale s =>
      obtain rfl : exhaleSet (A := El s) v w = O := orFault_eq_some hstep
      exact exhaleSet_supp (A := El s) hW1 ho
    | observe s =>
      obtain rfl : observeSet (A := El s) v w = O := orFault_eq_some hstep
      exact observeSet_supp (A := El s) ho
    | new =>
      obtain rfl : newSet (𝔸 := 𝔸) w = O := Option.some.inj hstep
      exact (newSet_supp ho).trans Finset.subset_union_right

end Machine

end SSA
