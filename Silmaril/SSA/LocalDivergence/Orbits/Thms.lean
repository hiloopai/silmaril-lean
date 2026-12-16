module

public import Silmaril.SSA.LocalDivergence.Orbits.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Limit

/-! Forward divergence for Neel Krishnaswami’s pools under finite
branching up to permutations fixing the known atoms. -/

public section
namespace SSA.LocalDivergence
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}
variable {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q q' : E.Q} {p : Part A W F}
  {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A W F)} {J' : Finset A → Set (Z × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)} {τ : Y → Z} {a : Y}

variable (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)

include H in
/-- A diverging approximation at every finite budget gives a single
divergence of the actual loop. This uses only the hypotheses on the
target in `H` and finite branching for shadow pools returning `X ⊕ Z`. -/
theorem limit_div (hf : FiniteBranching M sem (X ⊕ Z)) (hsd : sd ⊆ D)
    {z : Z} (ht : σ.pool.val t = some (Tree.dagger c' z, p))
    (ha : Supports (↑D : Set A) (Tree.ret z : Tree (thrSigF A F S).R Z)) (hj : (z, p) ∈ J' D)
    (hk : Known E D σ q) (hg : Good M sem D σ (E.part q))
    (hd : ∀ n, (sys M sem E).Div (D, σ.setThr t (Tree.cutOff c' (fun _ => ⊥) n z) p, q)) :
    (sys M sem E).Div (D, σ, q) :=
  Proofs.limit_div H hf hsd ht ha hj hk hg hd

include H hle in
/-- Replace a loop by its projected implementation in a fixed good
pool, preserving divergence without any environment move. -/
theorem transfer_div (hfin : FiniteBranching M sem (X ⊕ Z)) (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (ht : σ.pool.val t = some (Tree.dagger c a, p))
    (hk : Known E D σ q) (hg : Good M sem D σ (E.part q)) (hd : (sys M sem E).Div (D, σ, q)) :
    (sys M sem E).Div (D, σ.setThr t (Tree.dagger c' (τ a)) p, q) :=
  Proofs.transfer_div H hle hfin hsd ha hj ht hk hg hd

include H hle in
/-- Forward divergence for arbitrary projections under finite branching
up to fresh renaming. There is no bound on feedback, forks or locks,
or on the choices or moves of the named environment. -/
theorem transfer_divAt (hfin : FiniteBranching M sem (X ⊕ Z)) {T : Tbl A W F} {o : Option F}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y))
    (hj : (a, p) ∈ J D) (hs : Start E D T t p o q)
    (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q' :=
  Proofs.transfer_divAt H hle hfin hsd ha hj hs hf hd

end SSA.LocalDivergence
