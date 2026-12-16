module

public import Silmaril.SSA.ContextsComparison.FreeGuard.Defs
public import Silmaril.SSA.ContextsComparison.ActionRules.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Seq.Thms
public import Silmaril.SSA.MergeRuns.Thms
import Silmaril.Proofs.SSA.ContextsComparison.FreeGuard.Fixed
import Silmaril.Proofs.SSA.ContextsComparison.FreeGuard.Pool

/-!
# The no-free premise in Neel Krishnaswami’s concurrent SSA

Fixed-frame equality holds on the whole typed input. Open comparison
already fails on an empty-token input by simultaneous availability of
two cells. Both terms typecheck using only the pinned rules.
-/

public section

namespace SSA.ContextsComparison.FreeGuard

section Reachability

open Nom SepAlg Machine MergeRuns

variable {A W X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A X] {M : Machine A S W} {n D : Finset A} {c d c' : Tree S.R X} {h k g : W}

/-- Any frame that fits a reachable state on the left must fit some
reachable state on the right. Source binders avoid the known probe. -/
theorem reachable_room (ref : M.RefNom n c d h) (le : n ⊆ D)
    (hg : Supports (↑D : Set A) g) (r : M.ReachesAv D c h c' k) (ok : g ∈ room k) :
    ∃ a u, M.Reaches d h a u ∧ g ∈ room u :=
  Proofs.reachable_room ref le hg r ok

end Reachability

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg

local notation "Der" => CDer (specs ℕ) (eff ℕ) (ax ℕ)

/-- A concrete input with no tokens. -/
theorem inhabited_input : ((heap, emp), Obs.none) ∈ input.sat args :=
  Proofs.inhabited_input

/-- The ghost assertion determines the split at every entry. -/
theorem precise (γ : (model ℕ).env ctx) : ((footprint.wk (A := .unit)).fam γ).Determinate :=
  Proofs.precise γ

/-- The declared precondition and the ghost assertion are separate. -/
theorem independent :
    input.Entails ((liftA (thr ℕ) (footprint.star (((specs ℕ).sp SEOp.free).preAt address .unit))).star .top) :=
  Proofs.independent

/-- Both partial typings admit the same weakened effect. -/
theorem typed :
    Der (.reg .part target havocFirst input Fx.none) ∧ Der (.reg .part target freeFirst input Fx.none) :=
  Proofs.typed

section Comparison

open HeapInterference InhalePar

local notation "M" => Model.Mt (model ℕ)
local notation "endTree" => (Tree.ret PUnit.unit : Code ℕ)

variable {k l : ℕ} {g w : Heap ℕ} {D : Finset ℕ} {r : Code ℕ}

theorem den_havocFirst (γ : (model ℕ).env FreeGuard.ctx) :
    havocFirst.den γ = Tree.thrF (restore γ.1.2 (dropCell γ.2 (Tree.ret .unit))) :=
  Proofs.den_havocFirst γ

theorem den_freeFirst (γ : (model ℕ).env FreeGuard.ctx) :
    freeFirst.den γ = Tree.thrF (dropCell γ.2 (restore γ.1.2 (Tree.ret .unit))) :=
  Proofs.den_freeFirst γ

/-- The fixed frame may be arbitrarily large. Both orders have exactly
the outcome of returning with the second cell removed. -/
theorem fixed (j : Join (Heap.single k (.num 0)) g w) (hl : l ∈ g.dom) :
    (M).out (restore k (dropCell l endTree)) w = (M).out endTree (w.erase l) ∧
    (M).out (dropCell l (restore k endTree)) w = (M).out endTree (w.erase l) :=
  Proofs.fixed j hl

/-- The sequential machine with arbitrary fixed heap frame, tokens
and obligation agrees on both region denotations at every input. -/
theorem sequential (γ : (model ℕ).env FreeGuard.ctx) {p q : LPart ℕ (Heap ℕ) (thr ℕ).Fml}
    (hp : p ∈ input.sat γ) (hj : Join p.1.1 g q.1.1) :
    ((M).seq (thr ℕ).Fml).out (Tree.forget (havocFirst.den γ)) q =
      ((M).seq (thr ℕ).Fml).out (Tree.forget (freeFirst.den γ)) q :=
  Proofs.sequential γ hp hj

/-- The two steps bind no names. Even an observer that already knows
both names can wait while the thread executes them. -/
theorem releases (hne : k ≠ l) (D : Finset ℕ) :
    (M).ReachesAv D (dropCell l (restore k endTree)) (hStart k l)
      (takeBack k (some 0) endTree) emp :=
  Proofs.releases hne D

/-- Each prefix retains at least one of the two cells. -/
theorem retains (hne : k ≠ l)
    (t : (M).Reaches (restore k (dropCell l endTree)) (hStart k l) r w) :
    k ∈ w.dom ∨ l ∈ w.dom :=
  Proofs.retains hne t

/-- A move from the empty frame to one holding both cells distinguishes the orders. -/
theorem not_refNom (hk : k ∈ D) (hl : l ∈ D) (hne : k ≠ l) :
    ¬ (M).RefNom D (dropCell l (restore k endTree)) (restore k (dropCell l endTree)) (hStart k l) :=
  Proofs.not_refNom hk hl hne

end Comparison

/-- The free-first order fails even one-way observational refinement. -/
theorem separated :
    ¬ Pool.ShowsLe (model ℕ).Mt (thr ℕ).sem {1, 2}
      (freeFirst.den args) (havocFirst.den args) (heap, emp) :=
  Proofs.separated

theorem not_poolEq : ¬ PoolEqAt havocFirst freeFirst input :=
  Proofs.not_poolEq

/-- Neither flag permits unguarded exchange, even in the extended calculus. -/
theorem not_derivable (b : Bool) :
    ¬ CDer (specs ℕ) (eff ℕ) (ActionRules.Laws ℕ) (.eqReg b target havocFirst freeFirst input) :=
  fun e => not_poolEq (ActionRules.region e).2.2

theorem not_pinned (b : Bool) : ¬ Der (.eqReg b target havocFirst freeFirst input) :=
  fun e => not_derivable b (ActionRules.of_pinned e)

/-- The equation with a second havoc succeeds on this same input. -/
theorem repeated (b : Bool) :
    CDer (specs ℕ) (eff ℕ) (ActionRules.Laws ℕ)
      (.eqReg b target (CTm.havoc footprint freeFirst) freeFirst input) :=
  CDer.law' (.ax (.absorb .unit suffix precise independent))
    (ActionRules.of_pinned (UpTo.typing (CLaw.substClosed ax_substClosed) precise typed.2))
    (ActionRules.of_pinned typed.2)

end SSA.ContextsComparison.FreeGuard
