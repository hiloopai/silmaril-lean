module

public import Silmaril.SSA.Refinement.Context.Sync.Thms
public import Silmaril.SSA.Refinement.Context.Resume.Thms
public import Silmaril.SSA.Refinement.Context.Cut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong6.Thms
import Silmaril.Proofs.SSA.Refinement.Context.Loop

/-!
# Five-observation SC loop congruence

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.2, 4.11–12,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
As in his typed congruence both bodies preserve the same monotone restart invariant.
-/

public section

namespace SSA.Refinement.Context

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {sd : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hJ : Monotone J) (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
  (hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
  (hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
  (hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    NoFault.LeS M sem (fun _ => ∅) D (c a) (c' a) p)

include hW hM hE hI hsem hJ hcs hcs' hc hc' hle

/-- Replace any finite number of lower rounds followed by the upper loop. -/
theorem dagger_cut (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.cutOff c (Tree.dagger c') n a) (Tree.dagger c' a) p :=
  Proofs.dagger_cut hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm

/-- Lift pointwise refinement of typed loop bodies to the full loops,
including joint deadlock, divergence and infinite marked runs. -/
theorem dagger {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p :=
  Proofs.dagger hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

omit hle in
/-- Loop congruence for mutual refinement. -/
theorem dagger_equiv
    (eq : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.EquivS M sem (fun _ => ∅) D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.EquivS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p :=
  ⟨dagger hW hM hE hI hsem hJ hcs hcs' hc hc' (fun D a p s n j => (eq D a p s n j).1) hsd ha hm,
    dagger hW hM hE hI hsem hJ hcs' hcs hc' hc (fun D a p s n j => (eq D a p s n j).2) hsd ha hm⟩

end SSA.Refinement.Context
