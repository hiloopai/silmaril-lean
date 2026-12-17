module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThru.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThru.lean
   Revision 54a6cc9d1e617a33fcd017ce324b6fc3eac4483d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V54a6cc9d

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- Enlarging the reserved names narrows the class of starts. -/
theorem DetThru.mono {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : DetThru M sem D c p)
    (hD : D ⊆ D') : DetThru M sem D' c p :=
  fun E _ D₁ q t T o hD₁ => h E D₁ q t T o (hD.trans hD₁)

end SC.Pool

end SSA.V54a6cc9d
