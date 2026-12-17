module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Loop.Defs

/-!
# Feedback with descendants still live at the return

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u v

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Descendants

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml A Y : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 Y] (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
  (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))

/-- The root returns a feedback value into the outbox after `m`
rounds from a fitting named start with one thread. Other threads
may still be live. -/
def Back (m : ℕ) (x y : A × Part 𝔸 W Fml) : Prop :=
  ∃ (E : Env 𝔸 W Fml (Y ⊕ A)) (_ : MulAction (FinPerm 𝔸) E.Q)
    (D : Finset 𝔸) (q : E.Q) (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml) (v : State S E),
    let σ := Cfg.one T t (Tree.rounds c m x.1) x.2 o
    sd ∪ supp x.1 ⊆ D ∧ Start E D T t x.2 o q ∧ Fits sem σ (E.part q) ∧
      (sys M sem E).Reach (D, σ, q) v ∧ v.2.1.out.val t = some (.inr y.1, y.2)

/-- Ordinary continuation or a change of atom names fixing the parameters. -/
def Next (x y : A × Part 𝔸 W Fml) : Prop :=
  Back M sem sd c 1 x y ∨ ∃ π : FinPerm 𝔸, (∀ i ∈ sd, π i = i) ∧ y = π • x

/-- Finite closure. Different edges may use different named starts. -/
abbrev After := Relation.ReflTransGen (Next M sem sd c)

variable [∀ k, Nominal 𝔸 (S.Arg k)]

/-- A fixed context for testing every batch length from one entry.
The observer runs the peers and may resume the source parent. -/
structure Trial (x : A × Part 𝔸 W Fml) where
  env : Env 𝔸 W Fml Y
  action : MulAction (FinPerm 𝔸) env.Q
  names : Finset 𝔸
  table : Tbl 𝔸 W Fml
  root : 𝔸
  token : Option Fml
  state : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × env.Q
  bound : sd ∪ supp x.1 ⊆ names
  start : letI := action
    Start (env.loop M sem c fun _ => False) names table root x.2 token (state, false)
  fits : Fits sem (Cfg.one table root (c x.1) x.2 token) state.2.1

variable {A' : Type u} [Nominal 𝔸 A'] (τ : A → A')

/-- Changing one name of the returned input fails the forward order.
Both atoms are outside the initial reservation of the batch. -/
def Separated (D : Finset 𝔸) (w : A × Part 𝔸 W Fml) : Prop :=
  ∃ V i j, D ∪ supp w.1 ∪ supp w.2 ⊆ V ∧ j ∈ V ∧
    i ∈ privateNames D τ w.1 w.2 ∧ j ∉ D ∪ supp w.1 ∪ supp (τ w.1) ∪ supp w.2 ∧
    ¬ LeRet M sem V (Tree.dagger c w.1) (Tree.dagger c (FinPerm.swap i j • w.1)) w.2

variable {M sem sd c} in
/-- A marked return to *this* entry, with live descendants.
On every infinitely marked extension a private name is exposed
before either side forgets it. -/
def Trial.hit {x : A × Part 𝔸 W Fml} (ctx : Trial M sem sd c x)
    (m : ℕ) (z : A × Part 𝔸 W Fml) : Prop :=
  letI := ctx.action
  Incident M sem {z} c τ ctx.env ctx.names ctx.table ctx.root x.1 x.2 ctx.token ctx.state m

/-- Induct only at unavoidable contacts. From each successor and
each fixed context, arbitrarily late batch lengths suffice. -/
inductive Founded : A × Part 𝔸 W Fml → Prop
  | intro (x : A × Part 𝔸 W Fml) (delay : ∀ y, Trial M sem sd c y → ℕ → ℕ)
      (next : ∀ y, After M sem sd c x y → ∀ ctx n z,
        Trial.hit τ ctx (n + delay y ctx n) z → Founded z) : Founded x

/-- A certificate using only single-round returns. The finite stock
covers the private input names. One step either spends rank or adds
nothing to that stock. Neither marks nor the target body occur. -/
structure Rank (J : Set (A × Part 𝔸 W Fml)) {α : Type v} [Preorder α]
    (cost : A × Part 𝔸 W Fml → α) (stock : A × Part 𝔸 W Fml → Finset 𝔸) : Prop where
  private_mem : ∀ x ∈ J, privateNames sd τ x.1 x.2 ⊆ stock x
  bound : ∀ x ∈ J, stock x ⊆ sd ∪ supp x.1 ∪ supp x.2
  rename : ∀ x ∈ J, ∀ π : FinPerm 𝔸, (∀ i ∈ sd, π i = i) → cost (π • x) ≤ cost x
  step : ∀ x ∈ J, ∀ y, Back M sem sd c 1 x y →
    cost y < cost x ∨ (cost y ≤ cost x ∧ stock y ⊆ stock x)

/-- A sequence of source contact tests. Each stage uses one context
for *all* sufficiently long batches. `P` records evidence at the
exact returned entry, relative to that context's initial reservation.
Stages need not form one execution. -/
structure Chain (P : Finset 𝔸 → A × Part 𝔸 W Fml → Prop)
    (start : A × Part 𝔸 W Fml) (x a : ℕ → A × Part 𝔸 W Fml) (m : ℕ → ℕ)
    (ctx : ∀ i, Trial M sem sd c (a i)) : Prop where
  first : x 0 = start
  path : ∀ i, After M sem sd c (x i) (a i)
  edge : ∀ i, (ctx i).hit τ (m i) (x (i + 1)) ∧ P (ctx i).names (x (i + 1))
  grows : ∀ i, i < m i
  further : ∀ i k, m i ≤ k → ∃ z, (ctx i).hit τ k z ∧ P (ctx i).names z

end Descendants
end SSA.Pool.UniformSwap.Contact
