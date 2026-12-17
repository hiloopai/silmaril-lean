module

import Silmaril.SSA.KrishnaswamiStageInvariant.Comparison.Thms

/-! A fitting full pool may have an observer subpart whose own fit is
unknown. See NOTICES/KrishnaswamiSSA for the author of the two
results composed here. -/

namespace SSA.Vcf4d4394.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp TakesPool)
open _root_.SSA.V79f482db.SC.Pool (sdDark IsTake TakeChain)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml X : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- The terminal join passes the side test at the end of the dark
run, even if its position in the subsequent chain is unknown. -/
theorem joinExcludes (hyp : PEHyp M sem own)
    {L : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) L.Q]
    {D₀ D D₁ s PL PT : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p g₁ g₂ g₃ f : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t v : 𝔸}
    {o : Option Fml} {q q₁ : L.Q} {σ₁ σ₂ σ₃ : Cfg 𝔸 S W Fml X} {a : 𝔸} {r : Part 𝔸 W Fml}
    (order : LeR M sem Sp D₀ c c' p) (sub : D₀ ⊆ D)
    (start : Start L D T t p o q) (stop : StopOk sem Sp o)
    (fits : Fits sem (Cfg.one T t c p o) (L.part q))
    (tree : Supports (↑s : Set 𝔸) c') (part : supp (𝔸 := 𝔸) p ⊆ s) (tid : t ∈ s)
    (token : supp (𝔸 := 𝔸) o ⊆ s) (known : v ∈ D) (outside : v ∉ s)
    (run : (sdDark M sem L v).Reach ((D, Cfg.one T t c p o, q), ∅, ∅) ((D₁, σ₁, q₁), PL, PT))
    (partJoin : Join g₁ f (L.part q₁)) (chain : RawChain sem σ₁ g₁ σ₂ g₂)
    (mv : Move sem σ₂ g₂ (.node (.join a r)) σ₃ g₃) (poolSide : a ∈ PT) :
    v ∉ supp (𝔸 := 𝔸) r := by
  exact Comparison.framedProbe hyp order sub start stop fits tree part tid token known outside
    run partJoin chain mv poolSide

end SSA.Vcf4d4394.SC.Pool.Clients
