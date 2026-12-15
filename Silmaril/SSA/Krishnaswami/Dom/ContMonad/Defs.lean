module

public import Silmaril.SSA.Krishnaswami.Dom.Lfp.Thms
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Dom/ContMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# ω-continuous monads on types give iteration

`ContMonad` is the interface: a monad `T` on types in which every `T X` is an ω-complete
partial order with a least element, and sequencing is strict in its first argument and
ω-continuous in each argument.  Such a monad gives an indexed Elgot Freyd category over the
category of types (`ContMonad.toIndexedElgotFreyd`): a computation of type `A` in context `Δ`
is a function `Δ → T A`, and iteration is a least fixed point.  This is the argument of
`lab-assertions-theory.md` 2.4 ((M1)), stated for any such monad; the trees of 2.2 are an
instance (`SSA/Tree`).

The laws of iteration are proved from three facts about least fixed points
(`SSA/Dom/Lfp.lean`): `lfp_fix`, `lfp_le` and `lfp_induct`.
-/

@[expose] public section

universe u

namespace SSA

open OmegaCompletePartialOrder Dom

/-- A monad on types whose sets of computations are ω-complete partial orders with a least
element, with sequencing strict on the left and ω-continuous in each argument. -/
structure ContMonad where
  /-- computations returning an `X` -/
  T : Type u → Type u
  /-- each `T X` is an ω-complete partial order -/
  [cpo : ∀ X, OmegaCompletePartialOrder (T X)]
  /-- each `T X` has a least element -/
  [bot : ∀ X, OrderBot (T X)]
  /-- the unit -/
  ret {X : Type u} : X → T X
  /-- sequencing -/
  bind {X Y : Type u} : T X → (X → T Y) → T Y
  ret_bind {X Y : Type u} (x : X) (k : X → T Y) : bind (ret x) k = k x
  bind_ret {X : Type u} (t : T X) : bind t ret = t
  bind_assoc {X Y Z : Type u} (t : T X) (k : X → T Y) (l : Y → T Z) :
    bind (bind t k) l = bind t fun x => bind (k x) l
  /-- sequencing is strict in its first argument -/
  bot_bind {X Y : Type u} (k : X → T Y) : bind ⊥ k = ⊥
  /-- sequencing is ω-continuous in its first argument -/
  bind_cont_left {X Y : Type u} (k : X → T Y) : ωScottContinuous fun t => bind t k
  /-- sequencing is ω-continuous in its second argument -/
  bind_cont_right {X Y : Type u} (t : T X) : ωScottContinuous fun k : X → T Y => bind t k

namespace ContMonad

attribute [instance] ContMonad.cpo ContMonad.bot

variable (M : ContMonad.{u}) {Δ Δ' A A' B C : Type u}

/-- A function as a computation. -/
def pure (v : Δ → A) : Δ → M.T A := fun d => M.ret (v d)

/-- Sequencing, with the context kept. -/
def bindK (f : Δ → M.T A) (g : Δ × A → M.T B) : Δ → M.T B :=
  fun d => M.bind (f d) fun a => g (d, a)

/-- Case analysis on a sum. -/
def case (g₁ : Δ × A → M.T C) (g₂ : Δ × B → M.T C) : Δ × (A ⊕ B) → M.T C :=
  fun p => Sum.elim (fun a => g₁ (p.1, a)) (fun b => g₂ (p.1, b)) p.2

/-- One unfolding of a loop with body `g`, with `φ` for the rest of the loop. -/
def iterF (g : Δ × A → M.T (B ⊕ A)) (φ : Δ × A → M.T B) : Δ × A → M.T B :=
  fun p => M.bind (g p) (Sum.elim M.ret fun a => φ (p.1, a))

/-- Iteration: the least fixed point of `iterF g`. -/
noncomputable def iter (g : Δ × A → M.T (B ⊕ A)) : Δ × A → M.T B := lfp (M.iterF g)

theorem bind_mono_right {X Y : Type u} (t : M.T X) {k k' : X → M.T Y} (h : ∀ x, k x ≤ k' x) :
    M.bind t k ≤ M.bind t k' :=
  (M.bind_cont_right t).monotone h

/-- The codiagonal `(B + A) + A → B + A`. -/
abbrev codiag : (B ⊕ A) ⊕ A → B ⊕ A := TypeModel.Rel.codiag

end ContMonad

end SSA
