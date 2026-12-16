module

public import Silmaril.SSA.LocalDivergence.Defs
public import Silmaril.SSA.PoolTraces.Comparison.Finite.Thms
public import Silmaril.SSA.PoolTraces.History.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Frame
import Silmaril.Proofs.SSA.LocalDivergence.Suffix
import Silmaril.Proofs.SSA.LocalDivergence.Support
import Silmaril.Proofs.SSA.LocalDivergence.Disclosure

/-! # Divergence of Neel Krishnaswami's pools with local actions -/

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

/-- A compatible replacement frame preserves the thread, fresh set,
updated known names and entire successor pool of each step. -/
theorem step (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ g) (hσ : Supports (↑D : Set A) σ)
    (hg : supp g ⊆ D) (hg' : supp g' ⊆ D) (hf : Fits sem σ g')
    (h : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    ∃ N', Step M sem σ g' t B N' σ' ∧ D ∪ N' = D ∪ N :=
  Proofs.step hw hl hs hσ hg hg' hf h hd

variable {E : Env A W F X} {q q' : E.Q}

/-- A turn is possible exactly when it is possible in some compatible frame.
The table, pool and next set of known names agree literally. -/
theorem edge (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ (E.part q)) (hσ : Supports (↑D : Set A) σ)
    (hg : supp (E.part q) ⊆ D) {K : Finset A} :
    (sys M sem E).step (D, σ, q) (K, σ', q') ↔ q' = q ∧
      (autonomous M sem).step (D, σ) (K, σ') :=
  Proofs.edge hw hl hs hσ hg

/-- After the last move, existential choices of frames on individual
steps can be replaced by one fixed frame on the entire divergence witness. -/
theorem suffix (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ (E.part q)) (hσ : Supports (↑D : Set A) σ)
    (hg : supp (E.part q) ⊆ D) :
    (sys M sem E).Div (D, σ, q) ↔ (autonomous M sem).Div (D, σ) :=
  Proofs.suffix hw hl hs hσ hg

/-- Only the finite prefix needs the environment. The suffix can use
a different compatible frame at every turn, even with infinitely many forks. -/
theorem divAt [MulAction (FinPerm A) E.Q] (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ (E.part q)) (hk : Known E D σ q) :
    DivAt M sem E D σ q q' ↔ ∃ K u, (sys M sem E).Reach (D, σ, q) (K, u, q') ∧
      (autonomous M sem).Div (K, u) :=
  Proofs.divAt hw hl hs hk

/-- Only the names made by a step need to be added to a support of the
pool. The frame may contain other names, including names in `D` outside
`K`. Persistence and no invention suffice. -/
theorem step_support (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (hs : Good M sem D σ g) {K : Finset A} (hσ : Supports (↑K : Set A) σ)
    (h : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    Supports (↑(K ∪ B) : Set A) σ' :=
  Proofs.step_support hw hm hi hs hσ h hd

open PoolTraces.History

variable {R : Finset A}
variable [MulAction (FinPerm A) E.Q] {T : Tbl A W F} {p : Part A W F}
  {o : Option F} {u v : Tree (thrSigF A F S).R X} {K : Finset A}

/-- If the target starts without the reserved names, the first label
mentioning one cannot give it to the environment. Even the last move
may use an arbitrary compatible frame. -/
theorem first_output (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (hle : ShowsFinS M sem (fun _ => ∅) D u v p) (hv : SafeRet M sem D v p)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t u p o) (E.part q))
    (hr : R ⊆ D) (hk : Disjoint K R) (hsup : Supports (↑K : Set A) (Cfg.one T t v p o))
    {w : List (Event E)} {z z' : Finset A × Cfg A S W F X × E.Q}
    (hpath : Along M sem E w (D, Cfg.one T t u p o, q) z)
    (hclean : ∀ e ∈ w, Disjoint e.label.names R) {l : MvLbl A W F X} {b : Bool}
    (last : EMove sem E.part (fun a B N L a' => E.move a B N L b a' ∧ L = l) z z') :
    Disjoint l.given R :=
  Proofs.first_output hw hm hi hle hv hs hf hr hk hsup hpath hclean last

/-- If none of the labels puts a reserved name into the pool, none can
get one out. The initial environment state and part may contain these names. -/
theorem only_inputs (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (hle : ShowsFinS M sem (fun _ => ∅) D u v p) (hv : SafeRet M sem D v p)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t u p o) (E.part q))
    (hr : R ⊆ D) (hk : Disjoint K R) (hsup : Supports (↑K : Set A) (Cfg.one T t v p o))
    {w : List (Event E)} {z : Finset A × Cfg A S W F X × E.Q}
    (hpath : Along M sem E w (D, Cfg.one T t u p o, q) z)
    (hin : ∀ e ∈ w, Disjoint (e.label.names \ e.label.given) R) :
    ∀ e ∈ w, Disjoint e.label.names R :=
  Proofs.only_inputs hw hm hi hle hv hs hf hr hk hsup hpath hin

variable {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A W F)} {J' : Finset A → Set (Z × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)} {τ : Y → Z}

/-- A forgotten state name absent from the parameters, owned part,
thread id, run token and table cannot be disclosed by the source loop
before an input label mentions it. This holds on every finite prefix,
including exchanges with surviving children across arbitrarily many rounds. -/
theorem loop_disclosure (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {a : Y} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hr : R ⊆ D) (hk : Disjoint K R) (hT : Supports (↑K : Set A) T) (ht : t ∈ K)
    (ho : ∀ Q, o = some Q → supp Q ⊆ K) (hp : supp p ⊆ K) (hτ : sd ∪ supp (τ a) ⊆ K)
    {w : List (Event E)} {z : Finset A × Cfg A S W F X × E.Q}
    (hpath : Along M sem E w (D, Cfg.one T t (Tree.dagger c a) p o, q) z)
    (hin : ∀ e ∈ w, Disjoint (e.label.names \ e.label.given) R) :
    ∀ e ∈ w, Disjoint e.label.names R :=
  Proofs.loop_disclosure H hle hsd ha hj hs hf hr hk hT ht ho hp hτ hpath hin

end SSA.LocalDivergence
