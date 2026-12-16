module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolIdle.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSafe.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAdvance.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The step of a local thread, taken first (theorems.md (A6), for a pool)

A thread at an action that does not consult the frame (`Machine.LocalAct`) takes its step with one
outcome beside every frame: the part after composes with every frame that the part before
composed with, if the names that the step makes are not names of the frame.  So the step can
be taken before the steps of the other threads and the moves of the environment that came
before it: each of them is the same step, or the same move, beside the part after.

Here the thread is the one thread of a pool `σ₂` beside the pool `σ₁` of the others
(`Thread/PoolBeside.lean`), and the part of the environment of `σ₁` changes from `g` to `ga`.

* `Machine.LOut k v h B b h'`: the action has the outcome `νB. (b, h')` from the part `h`, beside some
  frame.  `LOut.move`: it has it beside every frame whose names are off `B`.
* `Keeps B g ga`: the part `ga` has the tokens of `g`, and composes with each frame of `g` whose names
  are off `B`.  `LOut.keeps`: the part of a thread after its step, in the place of the part
  before.
* `Cfg.env_swap`, `FitsAt.keeps`: a pool that fits `g` fits `ga`.
* `Step.keeps`: **a step of a thread of the pool beside `g` is its step beside `ga`**, with the same
  outcome, for an action that keeps its outcomes when the frame changes (`Machine.PersAct`).
* `AdvR`: a state of `σ₁` beside `E` with the thread at its node, and the state with the thread after
  its step.  `AdvR.step`, `AdvR.move`: a step of `σ₁` and a move of `E` from the first are a step and a
  move from the second, if the names that the step of the thread makes are not names of the
  states.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W)

/-- The action `(k, v)` has the outcome `νB. (b, h')` from the part `h`: it does not fault from `h`
alone, the names `B` are not names of `v`, and beside some frame it takes the step and keeps the
frame. -/
structure LOut (k : S.Kind) (v : S.Arg k) (h : W) (B : Finset 𝔸) (b : S.Ret k) (h' : W) :
    Prop where
  /-- no fault from the part alone -/
  safe : M.step ⟨k, v⟩ h ≠ none
  /-- the names made are not names of the argument -/
  apart : Disjoint B (supp v)
  /-- the step, beside some frame -/
  out : ∃ g w w', Join h g w ∧ M.ActStep ⟨k, v⟩ w B b w' ∧ Join h' g w'

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A part in the place of another -/

/-- The part `ga` in the place of `g`: it has the tokens of `g`, and it composes with each frame of `g`
whose names are off `B`. -/
def Keeps (B : Finset 𝔸) (g ga : Part 𝔸 W Fml) : Prop :=
  ga.2 = g.2 ∧ ∀ f fw : W, Join g.1 f fw → Disjoint B (supp f) → ∃ fwa, Join ga.1 f fwa

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- A state of the pool `σ₁` beside `E` with the pool `σ₂`, whose thread `s` is at a node, and the state in
which `s` has taken the step with the outcome `νB₀. (b₀, h')` and is at `c'`.  The second knows no
more names but `B₀`, and the names of `h'` are known in the first, or in `B₀`.  The pool `σ₂` has no
result. -/
inductive AdvR (M : Machine 𝔸 S W) (E : Env 𝔸 W Fml X) (s : 𝔸)
    (k₀ : S.Kind) (v₀ : S.Arg k₀) (B₀ : Finset 𝔸) (b₀ : S.Ret k₀) (h' : W)
    (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop
  | mk {D Da : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g₁ ga : Part 𝔸 W Fml} {q : E.Q}
      {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} :
      σ₂.pool.val s = some (c, p) → (∀ a, σ₂.out.val a = none) →
      BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ →
      BigJoin ((σ₂.setThr s c' (h', p.2)).part (E.part q)) (σ₂.setThr s c' (h', p.2)).slots ga →
      M.LOut k₀ v₀ p.1 B₀ b₀ h' → Da ⊆ D ∪ B₀ → supp h' ⊆ D ∪ B₀ →
      AdvR M E s k₀ v₀ B₀ b₀ h' c' (D, σ₁, (σ₂, g₁, q))
        (Da, σ₁, (σ₂.setThr s c' (h', p.2), ga, q))

end Pool

end SSA
