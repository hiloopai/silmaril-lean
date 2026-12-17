module

public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame.Thms
public import Silmaril.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyS4Chain.Thms

import Silmaril.Proofs.SSA.KrishnaswamiStageInvariant.Comparison

/-! Applying Neel Krishnaswami's frame and chain theorems to a subpart.
Independent Silmaril proof. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vcf4d4394.SC.Pool.Comparison

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp TakesPool)
open _root_.SSA.V79f482db.SC.Pool (sdDark IsTake TakeChain)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml X : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- A take never introduces a free lock or a stopped thread. Thus the pool-side
test on a move after the chain has the same value on the original sides. -/
theorem takesPool_iff {σ σ' σ'' : Cfg 𝔸 S W Fml X} {g g' g'' : Part 𝔸 W Fml}
    {PL PT PL' PT' : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (hc : TakeChain sem σ g PL PT σ' g' PL' PT') (mv : Move sem σ' g' l σ'' g'') :
    TakesPool PL' PT' l ↔ TakesPool PL PT l :=
  proof_takesPool_iff hc mv

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- Exclude an initially known name at a pool-side probe following the
given dark run. The chain and probe may use just a subpart of the
observer's resource. Fit of the whole follows from the run, and the
pool-side test refers only to its endpoint, before the raw chain. -/
theorem framedProbe (hyp : PEHyp M sem own)
    {L : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) L.Q]
    {D₀ D D₁ s PL PT : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p g₁ g₂ g₃ f : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t v : 𝔸}
    {o : Option Fml} {q q₁ : L.Q} {σ₁ σ₂ σ₃ : Cfg 𝔸 S W Fml X} {l : MvLbl 𝔸 W Fml X}
    (order : LeR M sem Sp D₀ c c' p) (sub : D₀ ⊆ D)
    (start : Start L D T t p o q) (stop : StopOk sem Sp o)
    (fits : Fits sem (Cfg.one T t c p o) (L.part q))
    (tree : Supports (↑s : Set 𝔸) c') (part : supp (𝔸 := 𝔸) p ⊆ s) (tid : t ∈ s)
    (token : supp (𝔸 := 𝔸) o ⊆ s) (known : v ∈ D) (outside : v ∉ s)
    (run : (sdDark M sem L v).Reach ((D, Cfg.one T t c p o, q), ∅, ∅) ((D₁, σ₁, q₁), PL, PT))
    (partJoin : Join g₁ f (L.part q₁)) (chain : RawChain sem σ₁ g₁ σ₂ g₂)
    (mv : Move sem σ₂ g₂ l σ₃ g₃) (take : TakesPool PL PT l) :
    v ∉ l.given :=
  proof_framedProbe hyp order sub start stop fits tree part tid token known outside run
    partJoin chain mv take

end SSA.Vcf4d4394.SC.Pool.Comparison
