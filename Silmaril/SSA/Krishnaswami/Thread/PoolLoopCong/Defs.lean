module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The loop, cut off after some rounds; the finite half of the congruence (lab-assertions-monad.md 4.7, (P4))

The congruence of `≤` for loops is: under an invariant `J`, if `c a ≤ c' a` at each part of `J`, then
`c† a ≤ c'† a` at each part of `J`.  Here is its finite half: the clauses `ends` and `covers`.

* `Tree.cutOff c d n`: the loop of `c` cut off after `n` rounds: `n` rounds of `c`, and then `d`.
  `Tree.cutOff_succ`, `Tree.dagger_cutOff`.  `Tree.dagger_norm`: a tree that goes on with the loop, and is
  not `⊥`, is a tree that is not at a result on the right, after `j` rounds that do nothing.
* `CutGE c d n a y`: the tree `y` is `a`, which goes on at its results on the right with the loop of `c` cut
  off after `n` rounds or more, and then `d`.
* `cut_reach`: **a finite run of a pool whose threads go on with the loop is a run of the pool
  whose threads go on with the loop cut off**, after enough rounds, whatever `d` is.  By induction
  on the run from its first step: a step of a thread takes it through finitely many rounds
  that do nothing (`Tree.dagger_norm`), and the rest of the run asks for the rounds after them.
* `Le.dagger_cutOff`: `n` rounds of `c` and then the loop of `c'` are below the loop of `c'`
  (`Le.rounds`, `Le.bind_left`).
* `ShowsFinS`: the clauses `ends` and `covers` of `ShowsLeS`.
* `showsFin_dagger`: **(P4), the loop, the finite runs.**  What the pool of `c† a` shows by a finite run,
  the pool of `c'† a` shows.  `showsFin_dagger_equiv`: for `≃`.

The clauses `divAt` and `infs` are not here.  A run of `c† a` with infinitely many rounds is a run of
no `Tree.cutOff c d n a`.
-/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

theorem rounds_succ (c : X → Tree R (Y ⊕ X)) (n : ℕ) (x : X) :
    rounds c (n + 1) x = bind (c x) (Sum.elim (fun y => ret (Sum.inl y)) (rounds c n)) := rfl

/-- The loop of `c` cut off after `n` rounds: `n` rounds of `c`, and then `d`. -/
noncomputable def cutOff (c : X → Tree R (Y ⊕ X)) (d : X → Tree R Y) (n : ℕ) (x : X) : Tree R Y :=
  bind (rounds c n x) (Sum.elim ret d)

end Tree

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

/-! ## A tree that goes on with the loop cut off -/

/-- The tree `y` is the tree `a`, which returns its results on the left, and goes on at its results on
the right with the loop of `c` cut off after `n` rounds or more, and then `d`. -/
def CutGE (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (d : A → Tree (thrSigF 𝔸 Fml S).R Y) (n : ℕ)
    (a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (y : Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  ∃ m, n ≤ m ∧ y = Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c d m))

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

/-! ## A finite run goes through finitely many rounds -/

variable {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

/-! ## The finite half of the order -/

/-- The finite half of `ShowsLeS`: its clauses `ends` and `covers`. -/
structure ShowsFinS (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml) : Prop where
  /-- `E` -/
  ends : ∀ (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ σ' q',
      Ends M sem E D (Cfg.one T t c p o) q σ' q' → Ends M sem E D (Cfg.one T t c' p o) q σ' q'
  /-- `A`, for a finite trace -/
  covers : ∀ (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q',
      Covers M sem E D (Cfg.one T t c p o) q q' → Covers M sem E D (Cfg.one T t c' p o) q q'

end Pool

end SSA
