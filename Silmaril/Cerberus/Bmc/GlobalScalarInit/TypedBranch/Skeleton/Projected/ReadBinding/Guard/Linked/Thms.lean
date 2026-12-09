module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Guard.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ProjectedGuardFromLinked

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open ExactRf.Semantics

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {c : ExactRf.Capture}
  {l : ExactRf.Linked s m c} {loc : SameLocation.Capture} {p : PointerSupport.Capture}
  {w : WritePayload.Capture} {bnd : TargetBounds.Capture}

/-- The linked source/operand assertions supply the local projected guard
premises: exact Common roots, the typed comparison and target bounds, and
an in-range specified input. No assumed read numeral, projected readout or
whole-solver admission is needed. -/
theorem guardPremises_of_linked (rf : Attributed l) (ptr : PointerSupport.Semantics.Attributed s m loc p)
    (write : WritePayload.Semantics.Attributed k.shape m p w) (target : TargetBounds.Linked s m bnd)
    (v : Valuation) (sat : Holds v c) (ps : PointerSupport.Semantics.Holds v.pnvi p)
    (ws : WritePayload.Semantics.Holds v.write w) (setup : TargetBounds.Holds bnd v.guard)
    (bind : GuardBinding.Semantics.Holds v.guard g) :
    ∃ z, GuardPremises c g v TargetBounds.low TargetBounds.high k.shape.body.compare z :=
  linkedPremisesProof rf ptr write target v sat ps ws setup bind

/-- With the actual projected syntax bound, the linked source and operand
pipeline determines the complementary arm evaluations. The read numeral,
bounds and local Common-clause obligations are consequences, not inputs. -/
theorem ReadBinding.activatesLinkedArms {e : Execution} (load : ReadBinding e 0)
    (yes : EventGuardBinding e 3) (no : EventGuardBinding e 4)
    (rf : Attributed l) (ptr : PointerSupport.Semantics.Attributed s m loc p)
    (write : WritePayload.Semantics.Attributed k.shape m p w) (target : TargetBounds.Linked s m bnd)
    (v : Valuation) (sat : Holds v c) (ps : PointerSupport.Semantics.Holds v.pnvi p)
    (ws : WritePayload.Semantics.Holds v.write w) (setup : TargetBounds.Holds bnd v.guard)
    (bind : GuardBinding.Semantics.Holds v.guard g) :
    ∃ z, eval v e.ast 40 load.primitive.term = some (.loadedInt (.specified z)) ∧
      eval v e.ast 40 yes.source.guardTerm = some (.bool (decide (z = k.shape.body.compare))) ∧
      eval v e.ast 40 no.source.guardTerm = some (.bool (!decide (z = k.shape.body.compare))) := by
  obtain ⟨z, h⟩ := guardPremises_of_linked rf ptr write target v sat ps ws setup bind
  exact ⟨z, load.activatesProjectedArms yes no h⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
