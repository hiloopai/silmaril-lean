module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics.Defs
public import Silmaril.Cerberus.Bmc.BaseWitness.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics.Selection

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {r : ExactRf.Capture}
  {l : ExactRf.Linked s m r} {c : Capture}
  {loc : SameLocation.Capture} {p : PointerSupport.Capture} {w : WritePayload.Capture} {bnd : TargetBounds.Capture}

/-- Conditional source elimination for the exact pinned comparison. The
actual selected CAT roots, both exact RF clauses and operand definitions, setup,
ordered location equations, pointer support, write producers and installed guard
slice must all hold in this one valuation. No model existence, least fixed point,
absolute clock values (other than the queued initial zero), or return join is asserted. -/
theorem selected (ln : Linked l c) (rf : ExactRf.Semantics.Attributed l)
    (ptr : PointerSupport.Semantics.Attributed s m loc p)
    (write : WritePayload.Semantics.Attributed k.shape m p w) (target : TargetBounds.Linked s m bnd)
    (v : Valuation) (cat : Holds v c) (rs : ExactRf.Semantics.Holds v.rf r)
    (ps : PointerSupport.Semantics.Holds v.rf.pnvi p) (ws : WritePayload.Semantics.Holds v.rf.write w)
    (ls : SameLocation.Holds v.rf.pnvi.location loc) (setup : TargetBounds.Holds bnd v.rf.guard)
    (bind : GuardBinding.Semantics.Holds v.rf.guard g) (compare : k.shape.body.compare = 17) : Selected v :=
  selectedProof ln rf ptr write target v cat rs ps ws ls setup bind compare

/-- Interpret the actual queued `co_init` root, including at inactive Events.
The exact typed match determines both its true and its false evaluations. -/
theorem coInit_eval (ln : Linked l c) (v : Valuation) (i : Fin Branch.Rows) :
    ∃ q ∈ c.entries, q.ends = ("clock", i.val, i.val) ∧ q.slots.isSome = true ∧
      eval v c q.term = some (.bool (if i.val = 0 then decide (v.coClock i.val = 0)
        else decide (0 < v.coClock i.val))) :=
  clockRootEval ln v i

/-- Relate the installed root to the local check after reindexing. The only
operand premises are initial classification and the exact transported clock. -/
theorem coInit_checkClock_iff (ln : Linked l c) (v : Valuation) {n : Nat}
    (e : Fin Branch.Rows ≃ Fin n) (w : BaseWitness.Witness n) (initial : Fin n → Bool)
    (i : Fin Branch.Rows) (hi : initial (e i) = decide (i.val = 0))
    (hw : w.clock (e i) = v.coClock i.val) :
    ∃ q ∈ c.entries, q.ends = ("clock", i.val, i.val) ∧ q.slots.isSome = true ∧
      (eval v c q.term = some (.bool true) ↔ w.checkClock initial (e i) = true) :=
  clockRootCheck ln v e w initial i hi hw

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics
