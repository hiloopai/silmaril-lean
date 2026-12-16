module

public import Silmaril.SSA.PoolTraces.Comparison.Defs
import Silmaril.Proofs.SSA.PoolTraces.Comparison.Uniformity

/-! Compare all four observations of safe loops. Only the forward theorem uses name retention.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolLoopCong5.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`,
`lean/SSA/Thread/PoolLoopCong6.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`,
`lean/SSA/Thread/PoolUnif2.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`. See `docs/projects/ssa-pool-comparison.md`. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 C] [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml Y}
  [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸}

/-- **Two loops with related states: the infinite traces.**  With the hypotheses, if the pool of the
one thread `c† a`, at a part of both invariants, has a run with infinitely many marked moves beside an
environment with names, so has the pool of `c'† b`, for `b` related to `a`. -/
theorem infs_loop (H : MappedLoopHyp M sem JL JR K₀ sd c c' lam rho) {D : Finset 𝔸} {a : A} {b : A'}
    {p : Part 𝔸 W Fml} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' b) p o) q :=
  proof_infs_loop H hsd ha hb heq hmL hmR hK hF hi

end Pool

end SSA

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C X Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 C] [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

section Stage

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p : Part 𝔸 W Fml}

/-- **Two loops with related states: the divergences.**  With the hypotheses, if the pool of the one
thread `c† a`, at a part of both invariants, diverges at a state of an environment with names, so does
the pool of `c'† b`, for `b` related to `a`. -/
theorem divAt_loop (H : MappedLoopHyp M sem JL JR K₀ sd c c' lam rho) {T : Tbl 𝔸 W Fml}
    {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (q' : E.Q) (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' b) p o) q q' :=
  proof_divAt_loop H hsd ha hb heq hmL hmR hK hF q' hd

end Stage

end Pool

end SSA

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- A map with a left inverse that has the names `sd` keeps the names of every state. -/
theorem keepsNames_of_leftInverse {sd : Finset 𝔸} (J₀ : Set (A × Part 𝔸 W Fml)) {τ : A → A'}
    {κ : A' → A} (hκ : FunSupports (↑sd : Set 𝔸) κ) (h : ∀ a, κ (τ a) = a) :
    KeepsNames sd J₀ τ :=
  proof_keepsNames_of_leftInverse J₀ hκ h

/-- The hypotheses of uniformity are those for two loops with related states, the loop of `c'` first:
its states are related to those of the loop of `c` by `τ`. -/
theorem UnifHyp.loopHyp' (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p) :
    MappedLoopHyp M sem J' J Set.univ sd c' c id τ :=
  UnifHyp.proof_loopHyp' H hle

/-- **Uniformity, `c'† (τ a) ≤ c† a`.**  Let the invariant `J` of `c` go into the invariant `J'` of `c'`
along `τ`, let both bodies be safe from their invariants, and let `c' (τ a) ≤ c a ; (id + τ)` at each
part of `J`.  Then `c'† (τ a) ≤ c† a` at each part of `J`. -/
theorem Le.unif' (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  Le.proof_unif' H hle hsd ha hm

section Names

variable {J₀ : Set (A × Part 𝔸 W Fml)}

/-- The hypotheses of uniformity, with `τ` that keeps the names of the states of the invariant, are
those for two loops with related states, the loop of `c` first. -/
theorem UnifHyp.loopHyp (H : UnifHyp M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) :
    MappedLoopHyp M sem (Machine.namesPost J₀) J' J₀ sd c c' τ id :=
  UnifHyp.proof_loopHyp H hJ₀ hN hle

/-- **Uniformity, `c† a ≤ c'† (τ a)`.**  Let the invariant of `c` be a set `J₀` with the names of the
loops, read with the names of the part known; let it go into the invariant `J'` of `c'` along `τ`, which
keeps the names of its states; let both bodies be safe from their invariants, and let
`c a ; (id + τ) ≤ c' (τ a)` at each part of the invariant.  Then `c† a ≤ c'† (τ a)` at each part of the
invariant. -/
theorem Le.unif (H : UnifHyp M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    Le M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  Le.proof_unif H hJ₀ hN hle hsd ha hm

/-- **Uniformity, for `≃`.**  With the hypotheses of `Le.unif`, if `c a ; (id + τ) ≃ c' (τ a)` at each
part of the invariant, then `c† a ≃ c'† (τ a)` at each part of the invariant. -/
theorem Equiv.unif (H : UnifHyp M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      Equiv M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    Equiv M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  Equiv.proof_unif H hJ₀ hN hle hsd ha hm

end Names

end Pool

end SSA
