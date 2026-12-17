module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Defs
public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Defs

/-!
# Names lost on original feedback

Independent criteria for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/ghost.md`, case (c) at
`40205948d21147ae5b2b42aff969102051e0c930`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Designated.SC.Std
open SSA.Std (sigD16)
open UniformSwap.Contact.Descendants
open scoped ProdAlg

/-- The parameter and owned part, including lock and thread tokens. -/
abbrev Entry (A : Type) [DecidableEq A] [Infinite A] (m : sigD16.LTy) :=
  (model A).lab m × Part A (Heap A) (thr A).Fml

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {k m m' : sigD16.LTy}

/-- Some real conversion exit erases this name from both the parameter
and part. Tokens and environment names count as retained. -/
def LostName (h : CTm (thr A) Γ ξ m' (.lab m)) (γ : (model A).env Γ) (x : Entry A m) (i : A) : Prop :=
  ∃ y v, (model A).Mt.Exits (Labels.base h γ x.1) x.2.1 ∅ y v ∧
    i ∈ (supp x.1 ∪ supp x.2.1) \ (supp γ ∪ supp y ∪ supp (v, x.2.2))

/-- A single original round actually returns to feedback in some named,
fitting context. Children may remain live. -/
abbrev Feedback (t : CTm (thr A) Γ ξ (.prod k m) (.lab m)) (γ : (model A).env Γ) :=
  Back (model A).Mt (thr A).sem (supp γ) (t.den γ) 1

variable (J : LTyR (thr A).parts Γ m)
  (t : CTm (thr A) Γ ξ (.prod k m) (.lab m)) (h : CTm (thr A) Γ ξ m' (.lab m))
  (γ : (model A).env Γ) (o : Obs)

/-- Read right to left. From x, follow returns or renamings fixing γ up to b.
From b, take returns alone to w, where a name absent at b is lost.
The witnesses for consecutive returns may use different observers. -/
def NewLoss (w x : Entry A m) : Prop :=
  x ∈ postD J γ o ∧ ∃ b ∈ postD J γ o,
    After (model A).Mt (thr A).sem (supp γ) (t.den γ) x b ∧
    Relation.ReflTransGen (Feedback t γ) b w ∧ w ∈ postD J γ o ∧
    ∃ i, i ∉ supp b ∧ LostName h γ w i

universe r

/-- A certificate to check on the original round and conversion.
The finite stock covers names the conversion may erase. Adding a
name costs rank. Other returns and renamings cannot increase rank. -/
structure LossRank {α : Type r} [Preorder α] (cost : Entry A m → α) (stock : Entry A m → Finset A) : Prop where
  covers : ∀ x ∈ postD J γ o, ∀ i, LostName h γ x i → i ∈ stock x
  bound : ∀ x ∈ postD J γ o, stock x ⊆ supp γ ∪ supp x
  rename : ∀ x ∈ postD J γ o, ∀ π : FinPerm A, (∀ i ∈ supp γ, π i = i) → cost (π • x) ≤ cost x
  step : ∀ x ∈ postD J γ o, ∀ w, Feedback t γ x w → cost w < cost x ∨ (cost w ≤ cost x ∧ stock w ⊆ stock x)

end SSA.LoopConversion.SilentTransfer
