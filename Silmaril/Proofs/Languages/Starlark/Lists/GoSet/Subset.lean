module

public import Silmaril.Languages.Starlark.Lists.GoSet.Subset.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Superset.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet.Proofs

theorem plansSubset_iff (heap : Heap) (receiver : Address) (operand : Value)
    (out : Except Error Bool) : PlansSubset heap receiver operand out ↔ planSubset heap receiver operand = out := by
  constructor
  · intro step
    cases step with
    | excluded shape => cases operand <;> first | rfl | exact (shape _ rfl).elim
    | operandFault right => simp [planSubset, (Runtime.observes_iff _ _ _).mp right, bind, Except.bind]
    | receiverFault right left =>
      simp [planSubset, (Runtime.observes_iff _ _ _).mp right, (Runtime.observes_iff _ _ _).mp left, bind, Except.bind]
    | receiverKeysFault right left codes =>
      simp [planSubset, (Runtime.observes_iff _ _ _).mp right, (Runtime.observes_iff _ _ _).mp left,
        (Snapshot.codesMembers_iff _ _ _).mp codes, bind, Except.bind]
    | operandKeysFault right left lc rc =>
      simp [planSubset, (Runtime.observes_iff _ _ _).mp right, (Runtime.observes_iff _ _ _).mp left,
        (Snapshot.codesMembers_iff _ _ _).mp lc, (Snapshot.codesMembers_iff _ _ _).mp rc, bind, Except.bind]
    | decided right left lc rc test =>
      simp [planSubset, (Runtime.observes_iff _ _ _).mp right, (Runtime.observes_iff _ _ _).mp left,
        (Snapshot.codesMembers_iff _ _ _).mp lc, (Snapshot.codesMembers_iff _ _ _).mp rc,
        (testsInclusion_iff _ _ _).mp test, bind, Except.bind, pure, Except.pure]
  · intro same
    subst out
    cases operand with
    | set right =>
      cases readRight : Runtime.readCell heap right with
      | error err =>
        simpa [planSubset, readRight, bind, Except.bind] using
          PlansSubset.operandFault (receiver := receiver) ((Runtime.observes_iff _ _ _).mpr readRight)
      | ok r =>
        obtain ⟨rhs, rf⟩ := r
        have hr := (Runtime.observes_iff _ _ _).mpr readRight
        cases readLeft : Runtime.readCell heap receiver with
        | error err =>
          simpa [planSubset, readRight, readLeft, bind, Except.bind] using
            PlansSubset.receiverFault hr ((Runtime.observes_iff _ _ _).mpr readLeft)
        | ok l =>
          obtain ⟨lhs, lf⟩ := l
          have hl := (Runtime.observes_iff _ _ _).mpr readLeft
          cases codesL : Snapshot.memberCodes Runtime.inputLimit lhs with
          | error err =>
            simpa [planSubset, readRight, readLeft, codesL, bind, Except.bind] using
              PlansSubset.receiverKeysFault hr hl ((Snapshot.codesMembers_iff _ _ _).mpr codesL)
          | ok leftCodes =>
            have lc := (Snapshot.codesMembers_iff _ _ _).mpr codesL
            cases codesR : Snapshot.memberCodes Runtime.inputLimit rhs with
            | error err =>
              simpa [planSubset, readRight, readLeft, codesL, codesR, bind, Except.bind] using
                PlansSubset.operandKeysFault hr hl lc ((Snapshot.codesMembers_iff _ _ _).mpr codesR)
            | ok rightCodes =>
              simpa [planSubset, readRight, readLeft, codesL, codesR, bind, Except.bind, pure, Except.pure] using
                PlansSubset.decided hr hl lc ((Snapshot.codesMembers_iff _ _ _).mpr codesR)
                  ((testsInclusion_iff _ _ _).mpr rfl)
    | _ => exact PlansSubset.excluded (by intro _ h; cases h)

theorem subsetRuns_iff (state : State) (receiver : Address) (operand : Value) (out : Outcome Value) :
    SubsetRuns state receiver operand out ↔ subsetAt receiver operand state = out := by
  constructor
  · intro ran
    cases ran with
    | fault plan => simp [subsetAt, (plansSubset_iff _ _ _ _).mp plan]
    | decided plan => simp [subsetAt, (plansSubset_iff _ _ _ _).mp plan]
  · intro same
    subst out
    unfold subsetAt
    split
    · exact SubsetRuns.fault ((plansSubset_iff _ _ _ _).mpr ‹_›)
    · exact SubsetRuns.decided ((plansSubset_iff _ _ _ _).mpr ‹_›)

end Silmaril.Languages.Starlark.Lists.GoSet.Proofs
