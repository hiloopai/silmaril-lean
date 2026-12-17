module

public import Silmaril.SSA.RunCong.Choice.Defs
public import Silmaril.SSA.RunCong.Choice.Prefix.Thms
import Silmaril.Proofs.SSA.RunCong.Choice.Bridge

/-!
From agreement of base prefixes to all five observations of a region.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace Pool

variable {Y : Type u} [Nominal 𝔸 Y] {a a' : Tree S.R X}
  {k : X → Tree (thrSigF 𝔸 Fml S).R Y}

/-- Compare two lifted prefixes with a common continuation by cutting the whole sequence.
The stop post can be arbitrary. No persistence or validity of the prefixes is needed. -/
theorem EquivR.bind_thrF_of_agreeNom_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ b w, M.step b w ≠ some ∅)
    (hp : supp p ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (ha' : Supports (↑D : Set 𝔸) a')
    (hk : FunSupports (↑D : Set 𝔸) k)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind (Tree.thrF a) k) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind (Tree.thrF a') k) p)
    (hag : M.AgreeNom D a a' p.1) :
    EquivR M sem Sp D (Tree.bind (Tree.thrF a) k) (Tree.bind (Tree.thrF a') k) p :=
  RunChoice.bind_thrF_of_agreeNom_runs hW hE hI hsem hnb hp ha ha' hk hv hv' hag

/-- The initial bridge for lifted base trees with run-valid endpoints. -/
theorem EquivRet.of_agreeNom_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ b w, M.step b w ≠ some ∅)
    (hp : supp p ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (ha' : Supports (↑D : Set 𝔸) a')
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF a) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF a') p)
    (hag : M.AgreeNom D a a' p.1) :
    EquivRet M sem D (Tree.thrF a) (Tree.thrF a') p :=
  RunChoice.of_agreeNom_runs hW hE hI hsem hnb hp ha ha' hv hv' hag

end Pool
end SSA

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' u v : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- The region bridge. Obtain validity of both lifted prefixes by replay and then
apply the agreement behind the common continuation. -/
theorem _root_.SSA.Designated.SC.AgreeAtRuns.poolEqAt
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (h : AgreeAtRuns r r' P)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P) :
    PoolEqAtR r r' P :=
  RunChoice.poolEqAt hE hI hW1 hnb h hv hv'

end Ref
end SSA.Designated
