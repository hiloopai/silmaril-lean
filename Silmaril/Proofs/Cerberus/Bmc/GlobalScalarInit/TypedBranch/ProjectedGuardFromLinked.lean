module

public import Mathlib.Tactic.FinCases
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Guard.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open ExactRf.Semantics

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {c : ExactRf.Capture}
  {l : ExactRf.Linked s m c} {loc : SameLocation.Capture} {p : PointerSupport.Capture}
  {w : WritePayload.Capture} {bnd : TargetBounds.Capture}

theorem linkedPremisesProof (rf : Attributed l) (ptr : PointerSupport.Semantics.Attributed s m loc p)
    (write : WritePayload.Semantics.Attributed k.shape m p w) (target : TargetBounds.Linked s m bnd)
    (v : Valuation) (sat : Holds v c) (ps : PointerSupport.Semantics.Holds v.pnvi p)
    (ws : WritePayload.Semantics.Holds v.write w) (setup : TargetBounds.Holds bnd v.guard)
    (bind : GuardBinding.Semantics.Holds v.guard g) :
    ∃ z, GuardPremises c g v TargetBounds.low TargetBounds.high k.shape.body.compare z := by
  have force := target.forces v.guard setup
  rw [target.minShape,target.maxShape] at force
  have compare := k.shape.admitted.2.2.2.1
  change GuardBinding.Semantics.Decision.InRange k.shape.global.observed.lo
    k.shape.global.observed.hi k.shape.body.compare at compare
  rw [target.minShape,target.maxShape] at compare
  have scope := s.decision
  rw [s.decision.1] at scope
  have read := rf.reads ptr write target v sat ps ws setup 0
  have specified : ∃ z, primitive v 0 = .specified z ∧
      GuardBinding.Semantics.Decision.InRange TargetBounds.low TargetBounds.high z := by
    rcases read.payload with ⟨_,z,hz,lo,hi⟩ | ⟨i,_,hi⟩
    · exact ⟨z,hz,lo,hi⟩
    · refine ⟨literal i,hi,?_⟩
      fin_cases i <;> decide
  obtain ⟨z,hz,range⟩ := specified
  exact ⟨z,scope,bind,force.1,force.2.1,force.2.2,compare,range,hz,
    (rf.exactTerms.2.2 0).1,(sat.2 0).1,(rf.exactTerms.2.1 3).1,(sat.1 3).1,
    (rf.exactTerms.2.1 4).1,(sat.1 4).1⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
