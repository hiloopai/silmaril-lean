module

import Silmaril.Cerberus.Bmc.CoreAdapter.Thms
import Silmaril.Cerberus.Bmc.PreexecCat.Defs
import Silmaril.Cerberus.Bmc.Cat.Program.Defs
meta import Silmaril.Cerberus.Bmc.CoreAdapter.Defs
meta import Silmaril.Cerberus.Bmc.PreexecCat.Defs
meta import Silmaril.Cerberus.Bmc.Cat.Program.Defs

namespace Silmaril.Tests.Cerberus.BmcCoreAdapter

open Silmaril.Cerberus
open Bmc.CoreAdapter Bmc.Preexec Bmc.PreexecCat Bmc.Cat

-- Only fences in this fixture, so no concrete memory values are needed.
private def model : MemoryModel where
  PointerValue := Unit
  IntegerValue := Unit
  FloatingValue := Unit
  MemValue := Unit
  Footprint := Unit

private abbrev Expr := Core.Expr model Unit Core.BaseType Nat
private abbrev Pure := Core.Pexpr model Core.BaseType Nat
private def cond : Pure := .mk [] .boolean (.sym 17)
private def unitValue : Pure := .mk [] .unit (.val .unit)
private def wildcard : Core.Pattern Nat := .mk [] (.base (none, .unit))
private def fence (pol : Core.Polarity) : Expr := .mk [] (.action (.mk pol (.mk .unknown () (.fence .seqCst))))
private def expr : Expr := .mk [] (.bound (.mk [] (.let_ wildcard unitValue
  (.mk [] (.sseq wildcard (.mk [] (.if_ cond (fence .neg) (fence .pos)))
    (.mk [] (.par [fence .pos, fence .pos])))))))

private def facts : Facts model Unit Core.BaseType Nat Bool where
  leaf p act := match act with
    | .mk _ _ (.fence .seqCst) => match p with
      | [0, 0, 0, 0] => some ⟨40, "then"⟩
      | [0, 0, 0, 1] => some ⟨20, "else"⟩
      | [0, 0, 1, 0] => some ⟨73, "left child"⟩
      | [0, 0, 1, 1] => some ⟨92, "right child"⟩
      | _ => none
    | _ => none
  condition p pe := match p, pe with
    | [0, 0, 0], .mk _ .boolean (.sym 17) => some id
    | _, _ => none

private def noDeps : DependencyCandidates := ⟨[], [], []⟩

private def inspect (v : Bool) : Option (List ActionId × List Polarity × Edges × Edges) :=
  match lowerPreexec facts expr noDeps with
  | .error _ => none
  | .ok p =>
    let η := toEnv p v ⟨fun _ => true, fun _ _ => false, fun _ _ _ => false⟩
    some (ids p, p.actions.map Action.polarity, p.asw,
      (η.observe (η.baseRel .asw)).map fun (a, b) => (actionId p a, actionId p b))

-- Run the typed Core expression through the checked adapter, generator and CAT
-- adapter. Both arms have raw candidates; exactly the chosen arm is active.
#guard inspect true == some
  ([40, 20, 73, 92], [.neg, .pos, .pos, .pos], [(40, 73), (40, 92), (20, 73), (20, 92)],
    [(40, 73), (40, 92)])
#guard inspect false == some
  ([40, 20, 73, 92], [.neg, .pos, .pos, .pos], [(40, 73), (40, 92), (20, 73), (20, 92)],
    [(20, 73), (20, 92)])

-- Weak sequencing does not introduce a pair from a syntactically negative leaf.
private def twoLeaves : Facts model Unit Core.BaseType Nat Bool :=
  { facts with leaf := fun p _ => match p with
    | [0] => some ⟨1, "first"⟩
    | [1] => some ⟨2, "second"⟩
    | _ => none }
#guard match lowerPreexec twoLeaves (.mk [] (.wseq wildcard (fence .neg) (fence .pos))) noDeps with
  | .ok p => p.po.isEmpty && activeB p false 2
  | .error _ => false

private def errorOf {α : Type} : Except Bmc.CoreAdapter.Error α → Option Bmc.CoreAdapter.Error
  | .ok _ => none
  | .error err => some err

#guard errorOf (lower facts [] (fence .pos)) == some (.missingLeaf [])
#guard errorOf (lower (σ := Bool) { facts with condition := fun _ _ => none } [] expr) ==
  some (.missingCondition [0, 0, 0])
#guard errorOf (lower facts [] (.mk [] (.par [fence .pos]))) == some (.unsupportedExpr [])
private def compareExchange : Expr := .mk [] (.action (.mk .pos (.mk .unknown ()
  (.compareExchangeStrong cond cond cond cond .seqCst .seqCst))))
-- Even a supplied leaf cannot authorize a constructor that expands into multiple actions.
#guard errorOf (lower { facts with leaf := fun _ _ => some ⟨7, "not a singleton"⟩ } [] compareExchange) ==
  some (.unsupportedAction [])
#guard match lowerPreexec facts (.mk [] (.pure unitValue)) noDeps with
  | .ok p => p.actions.isEmpty
  | .error _ => false
#guard errorOf (lowerPreexec { facts with leaf := fun _ _ => some ⟨7, "duplicate"⟩ } expr noDeps) ==
  some .duplicateActionId

-- The unreachable arm of this expression still has to be in the admitted
-- syntax. A successful predicate lookup cannot authorize a residual call.
private def residualCall : Expr := .mk [] (.ccall () cond cond [])
#guard errorOf (lower (σ := Bool) { facts with condition := fun _ _ => some (fun _ => true) } []
  (.mk [] (.if_ cond (.mk [] (.pure unitValue)) residualCall))) == some (.unsupportedExpr [1])

end Silmaril.Tests.Cerberus.BmcCoreAdapter
