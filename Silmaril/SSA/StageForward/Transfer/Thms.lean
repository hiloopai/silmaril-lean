module

public import Silmaril.SSA.StageForward.Rest.Thms
public import Silmaril.SSA.StagePrefix.Split.Thms
import Silmaril.Proofs.SSA.StageForward.Transfer

/-! Match the strict gate throughout an infinite marked run.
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
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {t : 𝔸}
  {E : Env 𝔸 W Fml Y}

open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Ve2a996fe.SC.Pool.Env (lazyOf)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {τ : A → X} {own : W → Finset 𝔸}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

open StagePrefix (flagged)
variable {R : Rel S E A X} {r₀ : RealSt S E A} {l₀ : LazySt S E X}
  {u₀ : Full S (SSA.SC.Pool.Env.liberal M sem E (fun _ => False))}

/-- Strict gated transfer with guarded responses. Only marked suffixes need
activity in the merged pool. -/
theorem gated_inf (hw : NomSepAlg.W1 𝔸 W) (hp : ∀ a, M.PersAct a)
    (resp : Responses M sem E own G Rs τ c Jr R)
    (good : ∀ K z p, G ⊆ K → (z, p) ∈ sumPost Set.univ (J K) → Jr z p)
    (ht : t ∈ r₀.1) (idle : r₀.2.2.1.pool = FMap.empty)
    (src : ∃ θ bs gh x, R θ bs gh x r₀ l₀) :
    let H := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    let P := goOn M sem E (fun _ => False) (Tree.go c)
    let L := lazyOf M sem E G Rs (fun _ => False)
    BRel sem H (Tree.go c) r₀ u₀ →
    Valid M sem H (fun _ => Set.univ) (fun _ => ∅) t u₀ →
    Valid M sem P (fun K => sumPost Set.univ (J K)) (fun _ => ∅) t r₀ →
    Sound M sem L l₀ →
    (∀ u, (sys M sem H).Reach u₀ u → (sys M sem H).Inf u → t ∈ u.2.1.pool.dom) →
    (sys M sem (P.gate (fun _ => False))).Inf (flagged r₀ false) →
    (sys M sem (L.gate (fun _ => False))).Inf (flagged l₀ false) :=
  Proofs.gated_inf hw hp resp good ht idle src

end SSA.Pool.StageForward
