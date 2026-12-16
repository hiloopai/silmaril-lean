module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitDeadlock.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# A unit that is stuck: `nb` does not follow from locality (notes/concurrent/hiding.md (N3))

A tree of the shape

    let ℓ = newlock[R]; acquire ℓ; let a = fork[P, Q] (acquire ℓ; …); join a; …

makes its lock and its child, and no token of them leaves.  Every run of its pool is stuck after
three steps: the child waits for `ℓ`, and the parent, which holds `ℓ`, waits for the child.  So its
unit does not have `nb`, and it does not have `ro`.

* `Deadlock c`: the shape, read on the tree.
* `Stage t n σ`: the pool after `n` steps: at `newlock`, at `acquire`, at `fork` with the lock held,
  and with the parent at `join a` and the child `a`, which the table has running, at `acquire ℓ`
  of the lock that the table has held.
* `Stage.step`: a step takes the stage `n` to the stage `n + 1`, and there is none from the
  stage `3`.
* `not_nbU_of_deadlock`, `not_roU_of_deadlock`: **(N3)**: beside the environment that does not
  move, with the empty table, no run ends and none diverges.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-! ## The shape -/

section Shape

variable (𝔸 S Fml X) in
/-- The tree is `fork[P, Q]`, with the child at `acquire ℓ` and the parent at `join` of the
child. -/
def AtForkJoin (ℓ : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∃ (P Q : Fml) (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X),
    c = Tree.node ⟨.inr .fork, (P, Q)⟩ κ ∧
    (∃ κc : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X,
      κ (Sum.inr PUnit.unit) = Tree.node ⟨.inr .acquire, ℓ⟩ κc) ∧
    ∀ a : 𝔸, ∃ κj : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X,
      κ (Sum.inl a) = Tree.node ⟨.inr .join, a⟩ κj

variable (𝔸 S Fml X) in
/-- The tree is `acquire ℓ`, and then `AtForkJoin ℓ`. -/
def AtAcquire (ℓ : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∃ κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X,
    c = Tree.node ⟨.inr .acquire, ℓ⟩ κ ∧ AtForkJoin 𝔸 S Fml X ℓ (κ PUnit.unit)

variable (𝔸 S Fml X) in
/-- **The shape of (N3)**:
`let ℓ = newlock[R]; acquire ℓ; let a = fork[P, Q] (acquire ℓ; …); join a; …`. -/
def Deadlock (c : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∃ (R : Fml) (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X),
    c = Tree.node ⟨.inr .newlock, R⟩ κ ∧ ∀ ℓ : 𝔸, AtAcquire 𝔸 S Fml X ℓ (κ ℓ)

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- `AtAcquire`, at a name that is equal to `ℓ`. -/
theorem AtAcquire.intro {ℓ ℓ' : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ'⟩ → Tree (thrSigF 𝔸 Fml S).R X} (e : ℓ' = ℓ)
    (h : AtForkJoin 𝔸 S Fml X ℓ (κ PUnit.unit)) :
    AtAcquire 𝔸 S Fml X ℓ (Tree.node ⟨.inr .acquire, ℓ'⟩ κ) := by
  subst e
  exact ⟨κ, rfl, h⟩

/-- The pool of the main thread `t` after `n` steps. -/
def Stage (t : 𝔸) : ℕ → Cfg 𝔸 S W Fml X → Prop
  | 0, σ => σ.pool.dom = {t} ∧ ∃ c p, σ.pool.val t = some (c, p) ∧ Deadlock 𝔸 S Fml X c
  | 1, σ => σ.pool.dom = {t} ∧ ∃ ℓ c p, σ.pool.val t = some (c, p) ∧ AtAcquire 𝔸 S Fml X ℓ c
  | 2, σ => σ.pool.dom = {t} ∧ ∃ ℓ c p R, σ.pool.val t = some (c, p) ∧
      AtForkJoin 𝔸 S Fml X ℓ c ∧ σ.lk.val ℓ = some (R, .held)
  | 3, σ => ∃ (a ℓ : 𝔸)
      (κc : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X)
      (κj : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X)
      (pc pp : Part 𝔸 W Fml) (R Q : Fml), a ≠ t ∧ σ.pool.dom ⊆ {t, a} ∧
      σ.pool.val a = some (Tree.node ⟨.inr .acquire, ℓ⟩ κc, pc) ∧
      σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κj, pp) ∧
      σ.lk.val ℓ = some (R, .held) ∧ σ.th.val a = some (Q, .running)
  | _ + 4, _ => False

end Shape

end Pool

end SSA
