module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Correctness

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics

open GuardBinding.Semantics

variable {t : TypedBranch.Capture} {o : Observations} {n : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o n u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture}
  {loc : SameLocation.Capture} {c : PointerSupport.Capture}

/-- The same algebra, folded over actual checked AST references and the exact
pattern, has the same result. This transports no solver valuation. -/
theorem foldMatched {α : Type} (num : Int → α) (app : Algebra α) (ast : MemoryAssertions.Capture)
    (fuel i : Nat) (p : Pattern) (h : matchTree ast fuel i p = true) :
    evalWith num app ast fuel i = evalPatternWith num app fuel p :=
  foldMatchedProof num app ast fuel i p h

/-- Interpret a constructor from the admitted six-event inventory. -/
theorem eventIdExact (i : Nat) (h : i < Branch.Rows) :
    eventId (GuardBinding.Semantics.Decision.wireName (eventName i)) = some i :=
  eventIdExactProof i h

/-- The slot evaluator reads the exact named Boolean used by the observed
unsimplified activity tree, from the very same guard valuation. -/
theorem observedActive (s : Dependencies.StaticActivity k d g) (v : Valuation) (i : Fin Branch.Rows) :
    Activity.observed k v.guard i = some (.bool (active v i)) :=
  activityProof s v i

/-- The asserted base for each event is the index of its actual PNVI pointer. -/
theorem Attributed.baseOperand (l : Attributed s m loc c) (v : Valuation) (sat : Holds v c)
    (i : Fin Branch.Rows) : v.location.baseIndex i.val = (rowPtr v i).index :=
  baseOperandProof l v sat i

/-- An active upstream row shares the selected symbolic PNVI index and the
four-byte inclusive span. This does not constrain the inactive arm. -/
theorem Attributed.footprint (l : Attributed s m loc c) (v : Valuation) (sat : Holds v c)
    (i : Fin Branch.Rows) (h : Activity.observed k v.guard i = some (.bool true)) :
    v.location.baseIndex i.val = v.base ∧ v.location.maxIndex i.val = v.base + 3 :=
  footprintProof l v sat i h

/-- The consequence for an ordered active pair, in particular a read and a
candidate write. No footprint fact for any other event is used. -/
theorem Attributed.activeSameLoc (l : Attributed s m loc c) (v : Valuation) (sat : Holds v c)
    (location : SameLocation.Holds v.location loc) (i j : Fin Branch.Rows)
    (hi : Activity.observed k v.guard i = some (.bool true))
    (hj : Activity.observed k v.guard j = some (.bool true)) : v.location.sameLoc i.val j.val = true :=
  l.pairs.pairSameLoc v.location location v.base i.val j.val (l.rows.1 i) (l.rows.1 j)
    (l.footprint v sat i hi) (l.footprint v sat j hj)

/-- Use the existing typed activity result with the same guard/setup and
pointer valuation. The specified in-range primitive read remains a premise. -/
theorem Attributed.typedSameLoc {b : TargetBounds.Capture} (l : Attributed s m loc c)
    (target : TargetBounds.Linked s m b) (v : Valuation) (sat : Holds v c)
    (location : SameLocation.Holds v.location loc) (setup : TargetBounds.Holds b v.guard)
    (bind : GuardBinding.Semantics.Holds v.guard g) (reads : Branch.ReadValues)
    (thread : Preexec.ThreadId) (hz : Branch.signed k.shape.global reads.guard)
    (load : observe v.guard s.link.guardLoad = some (.loaded (.specified reads.guard)))
    (i j : Fin Branch.Rows) (hi : (k.shape.fixed thread reads).active i = true)
    (hj : (k.shape.fixed thread reads).active j = true) : v.location.sameLoc i.val j.val = true :=
  l.activeSameLoc v sat location i j
    (hi ▸ target.agrees v.guard setup bind reads thread hz load i)
    (hj ▸ target.agrees v.guard setup bind reads thread hz load j)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics
