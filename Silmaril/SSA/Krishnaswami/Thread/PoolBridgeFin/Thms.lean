module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolBridgeFin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeFin.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Two pools with no thread, with the same table, rest and results, are the same. -/
theorem PRel.eq_of_dom_empty {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
    {σ τ : Cfg 𝔸 S W Fml X} (h : PRel Rt Eq σ τ) (hemp : σ.pool.dom = ∅) : τ = σ :=
  PRel.proof_eq_of_dom_empty h hemp

variable {E : Env 𝔸 W Fml X}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step or a move, beside a pool with the same roots.**  Let `σ` and `τ` have the same table,
rest, parts and results, and let the trees of each thread that is not at `⊥` have the same root, with
subtrees in `Rt`.  A step or a move of `σ` beside `E` is one of `τ`, to pools again so related. -/
theorem tr_rel {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
    {σ τ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hR : PRel Rt Eq σ τ)
    (hh : ∀ s c c' p, σ.pool.val s = some (c, p) → τ.pool.val s = some (c', p) → c ≠ ⊥ →
      Head Rt Eq c c')
    (h : (sys M sem E).tr (D, σ, q) u') :
    ∃ τ', (sys M sem E).tr (D, τ, q) (u'.1, τ', u'.2.2) ∧ PRel Rt Eq u'.2.1 τ' :=
  proof_tr_rel hR hh h

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A tree cut at a depth, if it is not `⊥`, has the root of the tree, with subtrees cut. -/
theorem head_isCut {a b : Tree (thrSigF 𝔸 Fml S).R X} (h : IsCut a b) (ha : a ≠ ⊥) :
    Head (IsCut (𝔸 := 𝔸) (Fml := Fml) (S := S) (X := X)) Eq a b :=
  proof_head_isCut h ha

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A tree that is not `⊥`, and the tree cut at a depth above `j + 1`, have the same root, with
subtrees cut at a depth above `j`. -/
theorem head_cutAbove {j : ℕ} {a b : Tree (thrSigF 𝔸 Fml S).R X} (h : CutAbove (j + 1) a b)
    (ha : a ≠ ⊥) : Head (CutAbove (𝔸 := 𝔸) (Fml := Fml) (S := S) (X := X) j) Eq a b :=
  proof_head_cutAbove h ha

/-! ## Runs of the pool of the trees cut at a depth -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A run of a pool whose trees are cut is a run of the pool of the trees.** -/
theorem reach_of_trunc {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach u u') {τ : Cfg 𝔸 S W Fml X} (hR : PRel IsCut Eq u.2.1 τ) :
    ∃ τ', (sys M sem E).Reach (u.1, τ, u.2.2) (u'.1, τ', u'.2.2) ∧ PRel IsCut Eq u'.2.1 τ' :=
  proof_reach_of_trunc h hR

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A run of a pool is a run of the pool of its trees cut at a depth.**  The run gives a bound
`n`: if the trees of the other pool are those of the pool cut at a depth above `j + n`, the other
pool takes the run, to trees cut at a depth above `j`. -/
theorem reach_trunc {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach u u') :
    ∃ n : ℕ, ∀ (j : ℕ) (τ : Cfg 𝔸 S W Fml X), PRel (CutAbove (j + n)) Eq u.2.1 τ →
      ∃ τ', (sys M sem E).Reach (u.1, τ, u.2.2) (u'.1, τ', u'.2.2) ∧
        PRel (CutAbove j) Eq u'.2.1 τ' :=
  proof_reach_trunc h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem ShowsLeS.inf {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : ShowsLeS M sem Sp s c c' p) :
    ShowsInfS M sem Sp s c c' p :=
  ⟨h.divAt, h.infs⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- What a pool shows is what it shows in the finite runs and in the infinite runs. -/
theorem ShowsFinS.shows {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : ShowsFinS M sem Sp s c c' p)
    (h' : ShowsInfS M sem Sp s c c' p) : ShowsLeS M sem Sp s c c' p :=
  ShowsFinS.proof_shows h h'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pools of one thread, of two trees in a relation. -/
theorem prel_one_of {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
    (T : Tbl 𝔸 W Fml) (t : 𝔸) {c c' : Tree (thrSigF 𝔸 Fml S).R X} (h : Rt c c')
    (p : Part 𝔸 W Fml) (o : Option Fml) : PRel Rt Eq (Cfg.one T t c p o) (Cfg.one T t c' p o) :=
  proof_prel_one_of T t h p o

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

open Pool in
/-- **(P7), for the finite runs.**  Let `c` and `c'` be equal at a type, for postconditions that grow
with the names known.  Beside every environment with names, what the pool of `c` shows in a finite
run, the pool of `c'` shows: the pools with no thread that a run ends at, and the states of the
environment that a run comes to.

A run of the pool of `c` is a run of the pool of `c` cut at a depth `n`.  The trees cut at `n` are in
the order of pools (`TEq.le_trunc`), so the pool of `c'` cut at `n` has such a run; and it is a run of
the pool of `c'`. -/
theorem TEq.showsFin (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEq sem Q Sp D₀ c c' p) :
    ShowsFinS M sem Sp D₀ c c' p :=
  TEq.proof_showsFin hW hM hE hI hsem hQ hSp h

open Pool in
/-- **(P7), from the infinite runs.**  Two trees equal at a type make pools that show the same, if
each shows the divergences and the infinite runs of the other: the ends and the finite traces are
`TEq.showsFin`, and safety is in `≈_T`. -/
theorem TEq.equivS_of_inf (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEq sem Q Sp D₀ c c' p)
    (hinf : ShowsInfS M sem Sp D₀ c c' p) (hinf' : ShowsInfS M sem Sp D₀ c' c p) :
    EquivS M sem Sp D₀ c c' p :=
  TEq.proof_equivS_of_inf hW hM hE hI hsem hQ hSp h hinf hinf'

open Pool in
/-- **(P7), for trees of a bounded depth of thread nodes.**  Two trees equal at a type, each of which
is itself cut at the depth `k` (no path has `k` thread nodes with a tree other than `⊥` after them),
make pools that show the same, in the four clauses. -/
theorem TEq.equivS_of_depth (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) {k : ℕ} (hc : Tree.trunc k c = c)
    (hc' : Tree.trunc k c' = c') (h : M.TEq sem Q Sp D₀ c c' p) : EquivS M sem Sp D₀ c c' p :=
  TEq.proof_equivS_of_depth hW hM hE hI hsem hQ hSp hc hc' h

end Machine

end SSA
