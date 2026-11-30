module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Dominance.Defs
public import Silmaril.Semantics.CallDominance.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCallDominance

public section

namespace Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Dominance

open Silmaril.Semantics.CallDominance
open Silmaril.Semantics.FunctionBag
open Silmaril.X86.MemEvent (Event)

theorem wire_iff {slot : Nat} {tailEffects : List Event}
    {src : FunctionId} {site : Nat} {dst : FunctionId} :
    (link slot tailEffects).flatten.Allows src (.internal site dst) ↔
      src = caller ∧ site = callSite ∧ dst = leaf :=
  Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCallDominance.wire_iff

theorem internal_iff {slot : Nat} {tailEffects : List Event} {src dst : FunctionId} :
    internalCall slot tailEffects src dst ↔ src = caller ∧ dst = leaf :=
  Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCallDominance.internal_iff

/-- For the scoped entrance policy, the immediate dominator of the leaf is
the caller, whose own parent is the synthetic root. -/
theorem tree (slot : Nat) (tailEffects : List Event) :
    DominatorTree (edge slot tailEffects) none parent :=
  Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCallDominance.tree slot tailEffects

theorem caller_dominates_leaf (slot : Nat) (tailEffects : List Event) :
    Dominates (edge slot tailEffects) none (some caller) (some leaf) :=
  ((tree slot tailEffects _ _).mp (.single (by decide))).1

/-- The retained leaf export provides a rooted path bypassing the caller when
the entrance policy admits it. -/
theorem leaf_bypass (slot : Nat) (tailEffects : List Event) :
    Bypasses (edgeWithExports slot tailEffects) none (some caller) (some leaf) :=
  Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCallDominance.leaf_bypass slot tailEffects

theorem caller_does_not_dominate_with_exports (slot : Nat) (tailEffects : List Event) :
    ¬ Dominates (edgeWithExports slot tailEffects) none (some caller) (some leaf) :=
  (leaf_bypass slot tailEffects).not_dominates

end Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Dominance
