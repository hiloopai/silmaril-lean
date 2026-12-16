module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.Refinement.RunOrder.Pool.Thms
import Silmaril.Proofs.SSA.Refinement.Outer.Reversal

/-!
# Reversal below a terminating deterministic first segment

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Refinement.Outer

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c d : Tree (thrSigF 𝔸 Fml S).R X}

variable (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
  (hP : ∀ a, M.PersAct a)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (h0 : ∀ a w, M.step a w ≠ some ∅)

include hW hE hI hP in
/-- Replacing only reachable exits suffices. The syntax may still contain thread nodes. -/
theorem cut_representation
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hΨ : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1) :
    M.psiDet X D (Tree.exits c) p.1 ∧
      M.AgreeNom D (Tree.cut c) (Tree.cut (Tree.thrF (𝔸 := 𝔸) (Fml := Fml) (Tree.exits c))) p.1 :=
  Proofs.cut_representation hW hE hI hP hp hs hΨ he

include hW hE hP in
/-- Erasing unreachable thread ends introduces no divergence. -/
theorem exits_terminates (hc : Supports (↑D : Set 𝔸) c)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1)
    (nf : ¬ M.Faults (Tree.cut c) p.1) (nd : ¬ M.Diverges (Tree.cut c) p.1) :
    ¬ M.Diverges (Tree.exits c) p.1 :=
  Proofs.exits_terminates hW hE hP hc he nf nd

include hW hE hI hP hsem h0

/-- Only the upper segment must be deterministic, return-only and nondivergent. -/
theorem reverse (hp : supp p.1 ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (det : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (ends : M.EndsIn (fun _ => Set.univ) D c p.1) (nd : ¬ M.Diverges (Tree.cut c) p.1)
    (le : NoFault.LeS M sem Sp D d c p) : NoFault.LeS M sem Sp D c d p :=
  Proofs.reverse hW hE hI hP hsem h0 hp hs det ends nd le

/-- Reversal in the released order on runs. The lower side may be run-valid only. -/
theorem reverse_runs (hp : supp p.1 ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (det : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (ends : M.EndsIn (fun _ => Set.univ) D c p.1) (nd : ¬ M.Diverges (Tree.cut c) p.1)
    (le : Pool.LeR M sem Sp D d c p) : Pool.LeR M sem Sp D c d p :=
  (RunOrder.leR_iff le.valid' le.valid).2
    (reverse hW hE hI hP hsem h0 hp hs det ends nd (RunOrder.of_leR le))

end SSA.Refinement.Outer
