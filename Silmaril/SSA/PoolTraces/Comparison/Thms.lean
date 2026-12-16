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
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`. See `docs/ssa/guides/ssa-pool-comparison.md`. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

section Infinite

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 C] [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml Y}
  [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸}

/-- At related entries, preserve the existence of a run with infinitely many marked moves. -/
theorem infs_loop (H : MappedLoopHyp M sem JL JR K₀ sd c c' lam rho) {D : Finset 𝔸} {a : A} {b : A'}
    {p : Part 𝔸 W Fml} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' b) p o) q :=
  proof_infs_loop H hsd ha hb heq hmL hmR hK hF hi

variable {D : Finset 𝔸} {q : E.Q} {a : A} {b : A'} {p : Part 𝔸 W Fml}

/-- At related entries, preserve divergence at the same environment state. -/
theorem divAt_loop (H : MappedLoopHyp M sem JL JR K₀ sd c c' lam rho) {T : Tbl 𝔸 W Fml}
    {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (q' : E.Q) (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' b) p o) q q' :=
  proof_divAt_loop H hsd ha hb heq hmL hmR hK hF q' hd

end Infinite

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- A left inverse supported by the parameters suffices for name retention. -/
theorem keepsNames_of_leftInverse {sd : Finset 𝔸} (J₀ : Set (A × Part 𝔸 W Fml)) {τ : A → A'}
    {κ : A' → A} (hκ : FunSupports (↑sd : Set 𝔸) κ) (h : ∀ a, κ (τ a) = a) :
    KeepsNames sd J₀ τ :=
  proof_keepsNames_of_leftInverse J₀ hκ h

/-- For reverse inclusion the left map is the identity. It retains all names. -/
theorem UnifHyp.loopHyp' (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p) :
    MappedLoopHyp M sem J' J Set.univ sd c' c id τ :=
  UnifHyp.proof_loopHyp' H hle

/-- Lift reverse inclusion from the rounds to the loops, even if `τ` drops names. -/
theorem Le.unif' (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  Le.proof_unif' H hle hsd ha hm

/-- A projection may drop a whole field if its names are covered by the
parameters, retained field or owned part. This criterion is exact. -/
theorem keepsNames_fst_iff (sd : Finset 𝔸) (J₀ : Set ((A × A') × Part 𝔸 W Fml)) :
    KeepsNames sd J₀ Prod.fst ↔
      ∀ a b p, ((a, b), p) ∈ J₀ → supp b ⊆ sd ∪ supp a ∪ supp p :=
  proof_keepsNames_fst_iff sd J₀

/-- Specialize the mapped comparison to the original congruence hypotheses. -/
theorem MappedLoopHyp.same {d : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (H : LoopHyp M sem J sd c d) :
    MappedLoopHyp M sem J J Set.univ sd c d id id :=
  MappedLoopHyp.proof_same H

section Names

variable {J₀ : Set (A × Part 𝔸 W Fml)}

/-- For forward inclusion the left map is `τ`. Name retention permits resumption. -/
theorem UnifHyp.loopHyp (H : UnifHyp M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) :
    MappedLoopHyp M sem (Machine.namesPost J₀) J' J₀ sd c c' τ id :=
  UnifHyp.proof_loopHyp H hJ₀ hN hle

/-- Lift forward inclusion from the rounds to the loops. The source invariant
is stable under permutations fixing the parameters, and `τ` keeps its names. -/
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

/-- Under the forward hypotheses, equivalence of the mapped rounds lifts to the loops. -/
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
