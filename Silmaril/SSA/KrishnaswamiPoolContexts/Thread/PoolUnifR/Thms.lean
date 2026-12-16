module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolUnif2.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRLoop.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

/-! ## A dead pool whose loops are cut off at `⊥` -/

section CutBot

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- **Where the pool of the loop cut off after `n` rounds, and then `⊥`, is stuck, the pool of the
loop is.**  The run is a run of the pool of the loop (`botCut_reach`); at its end no thread of the
first pool is at `⊥`, so each thread of the second has the root that it has in the first
(`head_botCut`), and a pool with the roots of a dead pool is dead (`dead_rel`). -/
theorem stuck_botCut {E : Env 𝔸 W Fml Y} (n : ℕ) {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {a : A} {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q}
    (hs : StuckAt M sem E D (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n a) p o) q q') :
    StuckAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q' :=
  proof_stuck_botCut n hs

end CutBot

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-! ## The rounds -/

/-- **The rounds on runs, one way.**  If a round of `c` with `τ` after is below a round of `c'` from the
image of the state, on runs, at each part of `J`, then so are `n` rounds. -/
theorem LeRet.rounds_unif (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) (Tree.rounds c' n (τ a)) p :=
  LeRet.proof_rounds_unif H hle n hsd ha hm

/-- **The rounds on runs, the other way.**  If a round of `c'` from the image of the state is below a
round of `c` with `τ` after, on runs, at each part of `J`, then so are `n` rounds. -/
theorem LeRet.rounds_unif' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.rounds c' n (τ a)) (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  LeRet.proof_rounds_unif' H hle n hsd ha hm

/-! ## The loops cut off -/

/-- **`n` rounds of `c`, and then the loop of `c'` from the image of the state, are below the loop of `c'`
from the image of the first state, on runs.** -/
theorem LeRet.unif_cutOff (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a) (Tree.dagger c' (τ a)) p :=
  LeRet.proof_unif_cutOff H hle n hsd ha hm

/-- **`n` rounds of `c'` from the image of a state, and then `⊥`, are below `n` rounds of `c` from the state,
and then `⊥`, on runs.** -/
theorem LeRet.unif_cutBot (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.cutOff c' (fun _ => ⊥) n (τ a)) (Tree.cutOff c (fun _ => ⊥) n a) p :=
  LeRet.proof_unif_cutBot H hle n hsd ha hm

/-! ## Uniformity -/

/-- **Uniformity on runs, `c'† (τ a) ≤ c† a`.**  With the hypotheses of `LeRev.unif'`, for the order on runs:
if `c' (τ a) ≤ c a ; (id + τ)` on runs at each part of `J`, then `c'† (τ a) ≤ c† a` on runs at each part of
`J`.  Nothing is asked of the names of `τ`. -/
theorem LeRet.unif' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  LeRet.proof_unif' H hle hsd ha hm

section Names

variable {J₀ : Set (A × Part 𝔸 W Fml)}

/-- **Uniformity on runs, `c† a ≤ c'† (τ a)`.**  With the hypotheses of `LeRev.unif`, for the order on runs:
the invariant of `c` is a set `J₀` with the names of the loops, read with the names of the part known,
and `τ` keeps the names of its states.  If `c a ; (id + τ) ≤ c' (τ a)` on runs at each part of the
invariant, then `c† a ≤ c'† (τ a)` on runs at each part of the invariant.  The names are for the runs
that do not end; the fifth clause does not use them. -/
theorem LeRet.unif (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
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
  LeRet.proof_unif H hJ₀ hN hle hsd ha hm

/-- **Uniformity on runs, for `≃`.**  With the hypotheses of `LeRet.unif`, if `c a ; (id + τ) ≃ c' (τ a)` on
runs at each part of the invariant, then `c† a ≃ c'† (τ a)` on runs at each part of the invariant. -/
theorem EquivRet.unif (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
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
  ⟨LeRet.unif H hJ₀ hN (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    LeRet.unif' H (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end Names

end Pool

end SSA
