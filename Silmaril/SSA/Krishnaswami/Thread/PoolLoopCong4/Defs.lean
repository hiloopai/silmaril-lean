module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong4.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rounds of a loop beside the environment that goes on (for (P4), loops)

What the infinite half of the congruence of `≤` for loops needs of one stage: from a pool whose
thread `t` is about to start a round, to the next such pool.

* `LoopHyp`: the hypotheses of the congruence.
* `Env.loop`: the environment beside the rounds of the loop.  It goes on with the loop, marks the
  steps of the threads that go on after a state in `F`, and takes a result on the right only after a
  marked move, or from a state in `F`.
* `gate_agree`: the environment that goes on with the loop of `c` and the one that goes on with
  the loop of `c'` agree, until a result on the right is in the outbox and the gate lets it through
  (`Taken`).
* `BdryAt`: a pool whose thread `t` is about to start a round: the first pool `σ₁`, with `t` at a
  result on the right, and with the state `x` of the environment that goes on it is the pool `σc` of
  the loop of `c`, and the pool of `u'` of the loop of `c'`.
* `BdryAt.start`: the pool of the one thread of the loop is such a pool.
* `BdryAt.prefix`: a finite run of the pool of the loop of `c` is a run of the first pool with
  enough rounds of `c` for `t`, beside the gate, from any flag.
* `BdryAt.poolLe`: the first pool with `m` rounds of `c` for `t` is below the one with `m` rounds of
  `c'`, beside the gate.
* `BdryAt.next`: where the first pool with rounds of `c'` has a result on the right in its outbox,
  it is such a pool again.
-/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- What the result of a round goes on with: the loop, at a result on the right. -/
noncomputable abbrev go (c : X → Tree R (Y ⊕ X)) : Y ⊕ X → Tree R Y := Sum.elim ret (dagger c)

theorem go_inr (c : X → Tree R (Y ⊕ X)) (x : X) : bind (ret (Sum.inr x)) (go c) = dagger c x :=
  ret_bind _ _

theorem rounds_go (c : X → Tree R (Y ⊕ X)) (n : ℕ) (x : X) :
    bind (rounds c n x) (go c) = dagger c x :=
  (dagger_rounds c n x).symm

end Tree

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

/-- The results on the left. -/
def leftPost : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml) := fun _ => {e | ∃ y, e.1 = Sum.inl y}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

/-! ## The gate, beside an environment that goes on -/

section Gate

variable {E : Env 𝔸 W Fml Y}

/-- A result on the right is in the outbox, and the gate lets it through. -/
def Taken (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)) :
    Prop :=
  (u.2.2.2 = true ∨ ok u.2.2.1) ∧
    ∃ (s : 𝔸) (a : A) (r : Part 𝔸 W Fml), u.2.1.out.val s = some (Sum.inr a, r)

end Gate

/-! ## The hypotheses of the congruence -/

/-- **The hypotheses of the congruence for loops**: the bodies `c` and `c'` are safe from each
part of the invariant `J`, for `J` again where they do not exit, and `c a ≤ c' a` at each part of
`J`. -/
structure LoopHyp (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) : Prop where
  /-- (W1) -/
  hW : NomSepAlg.W1 𝔸 W
  /-- the actions keep what persists -/
  hM : ∀ a, M.PersAct a
  /-- the machine is equivariant -/
  hE : M.Equivariant
  /-- the machine invents no name -/
  hI : M.NoInvent
  /-- the formulas are equivariant -/
  hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  /-- more names known keep the invariant -/
  hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂
  /-- the names of `c` -/
  hcs : FunSupports (↑sd : Set 𝔸) c
  /-- the names of `c'` -/
  hcs' : FunSupports (↑sd : Set 𝔸) c'
  /-- `c` is safe -/
  hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p
  /-- `c'` is safe -/
  hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p
  /-- the bodies are in the order -/
  hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    Le M sem D (c a) (c' a) p

/-- The environment beside the rounds of the loop of `c`: it goes on with the loop, marks the
steps of the threads that go on after a state in `F`, and takes a result on the right only after a
marked move, or from a state in `F`. -/
noncomputable abbrev Env.loop (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (F : E.Q → Prop) : Env 𝔸 W Fml (Y ⊕ A) :=
  (E.resume M sem (Tree.go c) F).gate
    fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2

/-- The permutations act on the states of the environment beside the rounds. -/
noncomputable instance Env.loopMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (E.loop M sem c F).Q :=
  Env.gateMulAction (E.resume M sem (Tree.go c) F) _

/-! ## A pool whose thread is about to start a round -/

/-- **A pool whose thread `t` is about to start a round.**  The first pool `σ₁` has `t` at the
result `a` on the right, with the part `r` in the invariant, and is good for `t` that only returns, in
the invariant; with the state `x` of the environment that goes on, it is the pool `σc` of the loop of `c`
beside `E` at `qc`, and the pool of `u'` of the loop of `c'`.  The names known are `D`. -/
structure BdryAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (t : 𝔸)
    (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
    (x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a : A) (r : Part 𝔸 W Fml)
    (σc : Cfg 𝔸 S W Fml Y) (qc : E.Q) (ρ' : Cfg 𝔸 S W Fml Y) : Prop where
  /-- the thread -/
  thr : σ₁.pool.val t = some (Tree.ret (Sum.inr a), r)
  /-- the first pool is good -/
  good : GoodQ M sem (only t fun D => sumPost Set.univ (J D)) D σ₁ x.2.1
  /-- the names of the loop are known -/
  base : sd ⊆ D
  /-- the names of the first pool -/
  pool : Supports (↑D : Set 𝔸) σ₁
  /-- the names of the state of the environment that goes on -/
  state : Supports (↑D : Set 𝔸) x
  /-- the pool of the loop of `c` -/
  left : FRel M sem E (Tree.go c) (D, σc, qc) (D, σ₁, x)
  /-- its names are known -/
  known : Known E D σc qc
  /-- the pool of the loop of `c'` -/
  right : PRel (Cont (Tree.go c')) NoRes σ₁ ρ'
  /-- beside `E` -/
  join : JRel sem E u' (D, ρ', x)

end Pool

end SSA
