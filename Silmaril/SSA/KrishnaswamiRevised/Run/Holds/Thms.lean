module

public import Silmaril.SSA.Krishnaswami.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Holds.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

/-! ### Validity with an effect at each exit (theory 6.6) -/

section HoldsL

variable {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
  {e : X → Fx}

/-- The rule of consequence, with the effects of the exits compared only at the exits that the
postcondition has. -/
theorem HoldsL.conseq_on (hE : M.Equivariant) {P' : Set W} {Q' : Set (X × W)} {e' : X → Fx}
    {sQ sQ' : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) (hQ' : Supports (↑sQ' : Set 𝔸) Q')
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (he' : ∀ (σ : FinPerm 𝔸) y, e' (σ • y) = e' y)
    (h : M.HoldsL m ε D₀ c P Q e) (hP : P' ⊆ P) (hQQ : Q ⊆ Q')
    (hee : ∀ y ∈ Q, (e' y.1).le (e y.1)) : M.HoldsL m ε D₀ c P' Q' e' :=
  ⟨h.1.conseq hE hQ hQ' hP hQQ, fun π hπ => ⟨(h.2 π hπ).1.mono hP,
    Triple.conseq hE (Fx.supports_restr hQ he) (Fx.supports_restr hQ' he') (h.2 π hπ).2 hP
      fun q hq => ⟨hQQ hq.1, (hee q hq.1).has hq.2⟩⟩⟩

end HoldsL

end Machine

end SSA
