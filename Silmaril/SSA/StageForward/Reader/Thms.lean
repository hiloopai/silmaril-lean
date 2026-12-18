module

public import Silmaril.SSA.StageForward.Batch.Thms
public import Silmaril.SSA.StageReader.Stage.Defs
import Silmaril.Proofs.SSA.StageForward.Reader

/-! Re-enter the reader or finish through the external join.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-forward.md`. -/

public section

universe u

namespace SSA.Pool.StageForward

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y}

open SSA.SC.Pool (LibSt)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {τ : A → X} {own : W → Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Ve2a996fe.SC.Pool (BackHyp)
open SSA.SC.Pool.Env (liberal)

variable {o : LibSt 𝔸 S W Fml Y E.Q} {s : Full S E} {m : Cfg 𝔸 S W Fml Y} {π : FinPerm 𝔸}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}

/-- At one common reservation the F0 outcome needs only the external join.
The other outcome enters the reader with an actual positive batch. -/
theorem advance
    (entry : StageReader.Next M sem E own J₀ J' sd G c b τ D T t a p tk o π s m)
    (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (hle : Compare M sem (Machine.namesPost J₀) sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (launches : Active M sem (liberal M sem E (fun _ => False)) t (D, Cfg.one T t (Tree.dagger c a) p tk, o) →
      ∀ k, 0 < k → ∃ n, k ≤ n ∧ Launch M sem E own G (Machine.namesPost J₀) c τ D T t a p tk o n) :
    (sys M sem E).Inf s ∨ StageReader.AfterMark M sem E own J₀ J' sd G c b τ D t s :=
  Proofs.advance entry h hle sdG hJ back ha mem launches

/-- Adapt StageReader's marked coinduction to the two forward outcomes.
The simulation is only needed at active reachable boundaries. -/
theorem external
    (entry : StageReader.Next M sem E own J₀ J' sd G c b τ D T t a p tk o π s m)
    (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (hle : Compare M sem (Machine.namesPost J₀) sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (launches : ∀ K T a p tk q π v m, D ⊆ K → (sys M sem E).Reach s v →
      Supports (↑K : Set 𝔸) a → (a, p) ∈ Machine.namesPost J₀ K →
      StageReader.Next M sem E own J₀ J' sd G c b τ K T t a p tk q π v m →
      Active M sem (liberal M sem E (fun _ => False)) t (K, Cfg.one T t (Tree.dagger c a) p tk, q) →
      ∀ k, 0 < k → ∃ n, k ≤ n ∧ Launch M sem E own G (Machine.namesPost J₀) c τ K T t a p tk q n) :
    (sys M sem E).Inf s :=
  Proofs.external entry h hle sdG hJ back ha mem launches

end SSA.Pool.StageForward
