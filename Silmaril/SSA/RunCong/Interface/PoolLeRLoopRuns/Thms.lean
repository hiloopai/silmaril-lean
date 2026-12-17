module

public import Silmaril.SSA.RunCong.Interface.PoolLeRLoopRuns.Defs
import Silmaril.Proofs.SSA.RunCong.Interface.PoolLeRLoopRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRLoopRuns.lean
   Revision 19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f.
   See docs/ssa/ssa-v2/comparisons/run-cong-interface.md. -/

@[expose] public section
universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {sd : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

/-- **The rounds of a body that is valid on runs are valid on runs**, for the invariant after
them. -/
theorem ValidRuns.rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D
      (Tree.rounds c n a) p :=
  RunCongProofs.ValidRuns.rounds hW hM hE hI hsem hJ hcs hc n hsd ha hm

section Loop

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
  (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
  (hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
  (hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
  (hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (c a) (c' a) p)

include hW hM hE hI hsem hJ hcs hcs' hc hc' hle

/-- **The rounds of a loop, on runs, for bodies valid on runs.**  Let the bodies `c` and `c'` be valid
on runs from each part of the invariant `J`, for `J` again where they do not exit, and let `c a ≤ c' a`
on runs at each part of `J`.  Then `n` rounds of `c` are below `n` rounds of `c'`, on runs. -/
theorem LeRet.rounds_runs (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.rounds c n a) (Tree.rounds c' n a) p :=
  RunCongProofs.LeRet.rounds_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm

/-- **`n` rounds of `c`, and then the loop of `c'`, are below the loop of `c'`, on runs**, for bodies
valid on runs. -/
theorem LeRet.dagger_cutOff_runs (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.cutOff c (Tree.dagger c') n a) (Tree.dagger c' a) p :=
  RunCongProofs.LeRet.dagger_cutOff_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm

/-- **Loops, on runs, the finite runs**, for bodies valid on runs.  What the pool of `c† a` shows by a
finite run, the pool of `c'† a` shows. -/
theorem showsFin_dagger_runs {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p :=
  RunCongProofs.showsFin_dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

/-- **Loops, on runs, the fifth clause**, for bodies valid on runs.  Where the pool of `c† a` is stuck,
the pool of `c'† a` is. -/
theorem ShowsStuckS.dagger_runs {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsStuckS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p :=
  RunCongProofs.ShowsStuckS.dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

/-- **Loops, on runs, from the two infinite clauses**, for bodies valid on runs.  Let the bodies `c`
and `c'` be valid on runs from each part of the invariant `J`, for `J` again where they do not exit,
and let `c a ≤ c' a` on runs at each part of `J`.  If the pool of `c'† a` has the divergences and the
infinite traces of the pool of `c† a`, then `c† a ≤ c'† a` on runs. -/
theorem LeRet.dagger_runs_of {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hinf : ShowsInfS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  RunCongProofs.LeRet.dagger_runs_of hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm hinf

end Loop

end Pool

end SSA

namespace SSA.SC.Pool
export _root_.SSA.Pool (showsFin_dagger_runs)

namespace ValidRuns
export _root_.SSA.Pool.ValidRuns (rounds)
end ValidRuns

namespace LeRet
export _root_.SSA.Pool.LeRet (rounds_runs dagger_cutOff_runs dagger_runs_of)
end LeRet

namespace ShowsStuckS
export _root_.SSA.Pool.ShowsStuckS (dagger_runs)
end ShowsStuckS
end SSA.SC.Pool
