module

public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Defs
public import Silmaril.SSA.RunCong.Interface.PoolLeRLoopRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Finite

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

/-- **The hypotheses of uniformity of stage 1 are those on runs**: bodies that are safe are valid on
runs, since the invariants grow with the names. -/
theorem UnifHypRev.runs (H : UnifHypRev M sem J J' sd c c' τ) : UnifHypR M sem J J' sd c c' τ :=
  UnifHypRev.proof_runs H

/-- A tree that is valid on runs for `J` at the states after it, with `τ` at those states, is valid for
`J'` after them. -/
theorem UnifHypR.valid_rmap (H : UnifHypR M sem J J' sd c c' τ) {D : Finset 𝔸}
    {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ht : ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D t p) :
    ValidRuns M sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D
      (Tree.bind t (Tree.rmap τ)) p :=
  UnifHypR.proof_valid_rmap H hsd ht

/-- `n` rounds of `c`, with `τ` at the states after them, are valid on runs, for `J'` after them. -/
theorem UnifHypR.valid_rounds_rmap (H : UnifHypR M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  UnifHypR.proof_valid_rounds_rmap H n hsd ha hm

/-- `n` rounds of `c'` from the image of a state of `J` are valid on runs, for `J'` after them. -/
theorem UnifHypR.valid_rounds' (H : UnifHypR M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (Tree.rounds c' n (τ a)) p :=
  UnifHypR.proof_valid_rounds' H n hsd ha hm

/-- The loop of `c` is valid on runs. -/
theorem UnifHypR.valid_dagger (H : UnifHypR M sem J J' sd c c' τ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  UnifHypR.proof_valid_dagger H hsd ha hm

/-- The loop of `c'` is valid on runs. -/
theorem UnifHypR.valid_dagger' (H : UnifHypR M sem J J' sd c c' τ) {D : Finset 𝔸}
    {b : A'} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A')) (hm : (b, p) ∈ J' D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c' b) p :=
  UnifHypR.proof_valid_dagger' H hsd hb hm

/-! ## The rounds -/

/-- **The rounds on runs, one way, for bodies valid on runs.**  If a round of `c` with `τ` after is
below a round of `c'` from the image of the state, on runs, at each part of `J`, then so are `n`
rounds. -/
theorem LeRet.rounds_unif_runs (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) (Tree.rounds c' n (τ a)) p :=
  LeRet.proof_rounds_unif_runs H hle n hsd ha hm

/-- **The rounds on runs, the other way, for bodies valid on runs.**  If a round of `c'` from the image
of the state is below a round of `c` with `τ` after, on runs, at each part of `J`, then so are `n`
rounds. -/
theorem LeRet.rounds_unif'_runs (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.rounds c' n (τ a)) (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  LeRet.proof_rounds_unif'_runs H hle n hsd ha hm

/-! ## The loops cut off -/

/-- **`n` rounds of `c`, and then the loop of `c'` from the image of the state, are below the loop of
`c'` from the image of the first state, on runs**, for bodies valid on runs. -/
theorem LeRet.unif_cutOff_runs (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a) (Tree.dagger c' (τ a)) p :=
  LeRet.proof_unif_cutOff_runs H hle n hsd ha hm

/-- **`n` rounds of `c'` from the image of a state, and then `⊥`, are below `n` rounds of `c` from the
state, and then `⊥`, on runs**, for bodies valid on runs. -/
theorem LeRet.unif_cutBot_runs (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.cutOff c' (fun _ => ⊥) n (τ a)) (Tree.cutOff c (fun _ => ⊥) n a) p :=
  LeRet.proof_unif_cutBot_runs H hle n hsd ha hm

/-! ## The finite runs -/

/-- **Uniformity on runs, the finite runs, one way**, for bodies valid on runs: the clauses `ends` and
`covers` of `c† a ≤ c'† (τ a)`. -/
theorem showsFin_unif_runs (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  proof_showsFin_unif_runs H hle hsd ha hm

/-- **Uniformity on runs, the finite runs, the other way**, for bodies valid on runs: the clauses
`ends` and `covers` of `c'† (τ a) ≤ c† a`. -/
theorem showsFin_unif'_runs (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  proof_showsFin_unif'_runs H hle hsd ha hm

end Pool

end SSA

namespace SSA.SC.Pool

namespace UnifHyp
export _root_.SSA.Pool.UnifHypRev (runs)
end UnifHyp

namespace UnifHypR
export _root_.SSA.Pool.UnifHypR (valid_rmap valid_rounds_rmap valid_rounds' valid_dagger valid_dagger')
end UnifHypR

namespace LeRet
export _root_.SSA.Pool.LeRet (rounds_unif_runs rounds_unif'_runs unif_cutOff_runs unif_cutBot_runs)
end LeRet

export _root_.SSA.Pool (showsFin_unif_runs showsFin_unif'_runs)

end SSA.SC.Pool
