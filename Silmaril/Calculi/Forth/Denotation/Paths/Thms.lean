module

public import Silmaril.Calculi.Forth.Denotation.Paths.Defs
public import Silmaril.Calculi.Forth.Effects.Thms
import Silmaril.Proofs.Calculi.Forth.Denotation.Paths.Finite
import Silmaril.Proofs.Calculi.Forth.Denotation.Paths.Infinite

/-! # Path observations and operational adequacy of the open Forth tree -/

public section
namespace Silmaril.Calculi.Forth.Denotation
open Effects Elgot

variable {A N P W B C : Type} {spec : PrimSpec A P W}
variable {t : ITree.Tree (Event A P W) B} {x y : B}
variable {p : P} {s : Store A W} {k : Reply A W → ITree.Tree (Event A P W) B}

/-! ## Observations independent of the machine -/

@[simp] theorem returns_ret : Returns spec (ITree.ret x) y ↔ x = y :=
  Proofs.returnsRet

theorem returns_vis :
    Returns spec (ITree.vis (.prim p s) k) x ↔ ∃ a, spec p s a ∧ Returns spec (k a) x :=
  Proofs.returnsVis

@[simp] theorem not_returns_bottom : ¬ Returns spec ITree.diverge x :=
  Proofs.noReturnsBottom

theorem returns_bind (f : B → ITree.Tree (Event A P W) C) (v : C) :
    Returns spec (t >>= f) v ↔ ∃ b, Returns spec t b ∧ Returns spec (f b) v :=
  Proofs.returnsBind f v

theorem blocked_vis : Blocked spec (ITree.vis (.prim p s) k) ↔ ¬ ∃ a, spec p s a :=
  Proofs.blockedVis

theorem not_returns_of_blocked (h : Blocked spec t) : ¬ Returns spec t x :=
  Proofs.blockedNoReturns h

theorem not_mayDiverge_of_blocked (h : Blocked spec t) : ¬ MayDiverge spec t :=
  Proofs.blockedNoDivergence h

/-- Admissible finite tree paths give a possible-value semantics for the tree monad. -/
@[expose] def treeSupport (spec : PrimSpec A P W) : Support (ITree.Tree (Event A P W)) where
  returns := Returns spec
  pure_iff _ _ := returns_ret
  bind_iff _ f v := returns_bind f v

@[simp] theorem treeSupport_spec (spec : PrimSpec A P W) :
    (treeSupport spec).spec request = spec := by
  funext p st a
  simp [Support.spec, treeSupport, request, returns_vis]

/-! ## Correspondence with the machine -/

variable {rules : Rules A N P} {c : Config A N P W} {v : Reply A W}

/-- At a fixed budget, a returned right summand records the exact suspended configuration. -/
theorem returns_runM_iff {n : Nat} {r : Result A N P W} :
    Returns spec (runM rules request n c) r ↔ Within rules spec n c r := by
  have h := runM_iff (rules := rules) (n := n) (c := c) (r := r) (treeSupport spec) request
  rw [treeSupport_spec] at h
  exact h.symm

/-- Finite paths reach precisely the residual trees of finite runs.
The number of machine steps need not equal the number of replies. -/
theorem reaches_iff {u : ITree.Tree (Event A P W) (Reply A W)} :
    Reaches spec (tree rules c) u ↔ ∃ n r, Runs rules spec n c r ∧ residual rules r = u :=
  Proofs.reachesIff

/-- Both successful and faulting executions retain their entire final store. -/
theorem returns_iff : Returns spec (tree rules c) v ↔ Exec rules spec c v :=
  Proofs.returnsIff

theorem mayBlock_iff :
    MayBlock spec (tree rules c) ↔ ∃ n d, Runs rules spec n c (.inr d) ∧ Stuck rules spec d :=
  Proofs.blockIff

/-- A single infinite path suffices, even if some other path returns or blocks. -/
theorem mayDiverge_iff : MayDiverge spec (tree rules c) ↔ Diverges rules spec c :=
  Proofs.divergesIff

/-- With no replies allowed, every step of an infinite execution must be silent. -/
theorem bottom_iff : tree rules c = ITree.diverge ↔ Diverges rules (fun _ _ _ => False) c :=
  Proofs.bottomIff

end Silmaril.Calculi.Forth.Denotation
