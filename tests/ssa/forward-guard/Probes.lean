module

import Silmaril.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyS4Chain.Thms

/-! A final continuation may collect a result after a chain of
table probes. Apply Neel Krishnaswami's theorem on the given path.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V77bedd6d.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)
open _root_.SSA.V79f482db.SC.Pool (TakeChain sdDark)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml X : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- The result itself omits the tested name. Only the hypotheses of
the original chain statement are needed, with the final label fixed. -/
theorem resultExcludes (hyp : PEHyp M sem own)
    {L : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) L.Q]
    {D₀ D D₁ s PL PT PL₂ PT₂ : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p g₂ g₃ rp : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t a v : 𝔸}
    {o ot : Option Fml} {q q₁ : L.Q} {σ₁ σ₂ σ₃ : Cfg 𝔸 S W Fml X} {z : X}
    (order : LeR M sem Sp D₀ c c' p) (sub : D₀ ⊆ D)
    (start : Start L D T t p o q) (stop : StopOk sem Sp o)
    (fits : Fits sem (Cfg.one T t c p o) (L.part q))
    (tree : Supports (↑s : Set 𝔸) c') (part : supp (𝔸 := 𝔸) p ⊆ s) (tid : t ∈ s)
    (token : supp (𝔸 := 𝔸) o ⊆ s) (known : v ∈ D) (outside : v ∉ s)
    (run : (sdDark M sem L v).Reach ((D, Cfg.one T t c p o, q), ∅, ∅) ((D₁, σ₁, q₁), PL, PT))
    (chain : TakeChain sem σ₁ (L.part q₁) PL PT σ₂ g₂ PL₂ PT₂)
    (mv : Move sem σ₂ g₂ (.cont a z rp ot) σ₃ g₃) (finalFit : Fits sem σ₃ g₃) :
    v ∉ supp (𝔸 := 𝔸) z := by
  have h := givenChainOk hyp L D₀ D c c' p T t o q s v D₁ σ₁ σ₂ σ₃ q₁ g₂ g₃ PL PT PL₂ PT₂
    (.cont a z rp ot) order sub start stop fits tree part tid token known outside run chain mv finalFit trivial
  exact fun hz => h (Finset.mem_union_right _ (Finset.mem_union_left _ hz))

end SSA.V77bedd6d.SC.Pool.Clients
