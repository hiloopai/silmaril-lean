module

public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Finite.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolUnif2.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLeRLoopRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Full

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifRuns.lean
   Revision e71045f52a7cb656dc32970dc2fde64ac5a110ec. See docs/ssa/ssa-v2/comparisons/krishnaswami-unif-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-! ## Uniformity -/

/-- The hypotheses of uniformity on runs are those for two loops with related states, the loop of `c'`
first: its states are related to those of the loop of `c` by `τ`. -/
theorem UnifHypR.loopHyp' (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p) :
    LoopHypRuns M sem J' J Set.univ sd c' c id τ :=
  UnifHypR.proof_loopHyp' H hle

/-- **Uniformity on runs, `c'† (τ a) ≤ c† a`, for bodies valid on runs** (refinement.md 4.15, row 5).
Let the invariant `J` of `c` go into the invariant `J'` of `c'` along `τ`, let both bodies be valid on
runs from their invariants, and let `c' (τ a) ≤ c a ; (id + τ)` on runs at each part of `J`.  Then
`c'† (τ a) ≤ c† a` on runs at each part of `J`.  Nothing is asked of the names of `τ`.  It is `LeRet.unif'`
(`PoolUnifR.lean`) with `ValidRuns` for `M.SafeD`. -/
theorem LeRet.unif'_runs (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  LeRet.proof_unif'_runs H hle hsd ha hm

section Names

variable {J₀ : Set (A × Part 𝔸 W Fml)}

/-- The hypotheses of uniformity on runs, with `τ` that keeps the names of the states of the
invariant, are those for two loops with related states, the loop of `c` first. -/
theorem UnifHypR.loopHyp (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) :
    LoopHypRuns M sem (Machine.namesPost J₀) J' J₀ sd c c' τ id :=
  UnifHypR.proof_loopHyp H hJ₀ hN hle

/-- **Uniformity on runs, `c† a ≤ c'† (τ a)`, for bodies valid on runs** (refinement.md 4.15, row 5).
The invariant of `c` is a set `J₀` with the names of the loops, read with the names of the part known,
and `τ` keeps the names of its states.  Let both bodies be valid on runs from their invariants.  If
`c a ; (id + τ) ≤ c' (τ a)` on runs at each part of the invariant, then `c† a ≤ c'† (τ a)` on runs at each
part of the invariant.  It is `LeRet.unif` (`PoolUnifR.lean`) with `ValidRuns` for `M.SafeD`. -/
theorem LeRet.unif_runs (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  LeRet.proof_unif_runs H hJ₀ hN hle hsd ha hm

/-- **Uniformity on runs, for `≃`, for bodies valid on runs.**  With the hypotheses of
`LeRet.unif_runs`, if `c a ; (id + τ) ≃ c' (τ a)` on runs at each part of the invariant, then
`c† a ≃ c'† (τ a)` on runs at each part of the invariant. -/
theorem EquivRet.unif_runs (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    EquivRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  EquivRet.proof_unif_runs H hJ₀ hN hle hsd ha hm

end Names

end Pool

end SSA

namespace SSA.SC.Pool

namespace UnifHypR
export _root_.SSA.Pool.UnifHypR (loopHyp' loopHyp)
end UnifHypR

namespace LeRet
export _root_.SSA.Pool.LeRet (unif'_runs unif_runs)
end LeRet

namespace EquivRet
export _root_.SSA.Pool.EquivRet (unif_runs)
end EquivRet

end SSA.SC.Pool
