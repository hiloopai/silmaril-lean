module

public import Silmaril.SSA.StageDemand.Thms
public import Silmaril.SSA.StageReader.Progress.Defs

/-! A negative test for Silmaril's batch premise in the comparison
of Neel Krishnaswami's marked loops. -/

public section

universe u

namespace SSA.Pool.StageDemand

open Nom SepAlg
open SSA.SC.Pool (LibSt)
open StageReader (Next BatchProgress)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd G D K : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {τ : A → A'} {q : LibSt 𝔸 S W Fml Y E.Q} {U : Set (LibSt 𝔸 S W Fml Y E.Q)}
  {π : FinPerm 𝔸} {m : Cfg 𝔸 S W Fml Y} {s v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

/-- One reachable boundary with a waiting liberal observer rules out
`BatchProgress` for the fixed root. The original and public bodies may differ. -/
theorem WaitsForResult.not_batchProgress
    (wait : WaitsForResult (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) (fun _ => False) U)
    (sub : D ⊆ K) (path : (sys M sem E).Reach s v)
    (ha : Supports (↑K : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ K)
    (next : Next M sem E own J₀ J' sd G c b τ K T t a p tk q π v m) (hq : q ∈ U) :
    ¬ BatchProgress M sem E own J₀ J' sd G c b τ D t s := by
  intro progress
  obtain ⟨_, _, batch⟩ := progress K T a p tk q π v m sub path ha mem next
  exact wait.not_gated_inf (by exact hq) _ _ batch

end SSA.Pool.StageDemand
