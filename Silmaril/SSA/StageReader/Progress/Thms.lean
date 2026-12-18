module

public import Silmaril.SSA.StageReader.Progress.Defs
public import Silmaril.SSA.StageReader.Batch.Thms
import Silmaril.Proofs.SSA.StageReader.Progress

/-! Coinduction for Neel Krishnaswami’s marked loop comparison.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {o : LibSt 𝔸 S W Fml Y E.Q} {D G : Finset 𝔸} {p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml}
  {a : A} {T : Tbl 𝔸 W Fml} {π : FinPerm 𝔸} {m : Cfg 𝔸 S W Fml Y}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {own : W → Finset 𝔸}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

/-- Repeated gated public batches yield infinitely many external marks.
A finite path between a mark and the next stage is allowed. -/
theorem Next.external
    (entry : Next M sem E own J₀ J' sd G c b τ D T t a p tk o π s m)
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (forward : BatchProgress M sem E own J₀ J' sd G c b τ D t s) : (sys M sem E).Inf s :=
  Proofs.Next.external entry unif sdG hJ back ha mem forward

end SSA.Pool.StageReader
