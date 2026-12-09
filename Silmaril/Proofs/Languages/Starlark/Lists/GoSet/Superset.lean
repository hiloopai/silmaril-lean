module

public import Silmaril.Languages.Starlark.Lists.GoSet.Superset.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet.Proofs

theorem testsInclusion_iff (lhs rhs : List ScalarKey) (flag : Bool) :
    TestsInclusion lhs rhs flag ↔ codesSuperset lhs rhs = flag := by
  induction rhs generalizing flag with
  | nil => constructor
           · intro h; cases h; rfl
           · intro h; cases h; exact .empty
  | cons code rest ih =>
    by_cases hit : code ∈ lhs
    · constructor
      · intro h
        cases h with
        | miss miss => exact (miss hit).elim
        | hit _ tail => simpa [codesSuperset, hit] using (ih _).mp tail
      · intro h
        exact .hit hit ((ih _).mpr (by simpa [codesSuperset, hit] using h))
    · constructor
      · intro h
        cases h with
        | miss _ => simp [codesSuperset, hit]
        | hit yes _ => exact (hit yes).elim
      · intro h
        have eq : false = flag := by simpa [codesSuperset, hit] using h
        exact eq ▸ TestsInclusion.miss hit

theorem codesSuperset_true_iff (lhs rhs : List ScalarKey) :
    codesSuperset lhs rhs = true ↔ ∀ code ∈ rhs, code ∈ lhs := by
  simp [codesSuperset]

theorem plansSuperset_iff (heap : Heap) (receiver : Address) (operand : Value)
    (out : Except Error Bool) : PlansSuperset heap receiver operand out ↔ planSuperset heap receiver operand = out := by
  constructor
  · intro step
    cases step with
    | excluded shape => cases operand <;> first | rfl | exact (shape _ rfl).elim
    | operandFault right => simp [planSuperset, (Runtime.observes_iff _ _ _).mp right, bind, Except.bind]
    | receiverFault right left =>
      simp [planSuperset, (Runtime.observes_iff _ _ _).mp right, (Runtime.observes_iff _ _ _).mp left, bind, Except.bind]
    | receiverKeysFault right left codes =>
      simp [planSuperset, (Runtime.observes_iff _ _ _).mp right, (Runtime.observes_iff _ _ _).mp left,
        (Snapshot.codesMembers_iff _ _ _).mp codes, bind, Except.bind]
    | operandKeysFault right left lc rc =>
      simp [planSuperset, (Runtime.observes_iff _ _ _).mp right, (Runtime.observes_iff _ _ _).mp left,
        (Snapshot.codesMembers_iff _ _ _).mp lc, (Snapshot.codesMembers_iff _ _ _).mp rc, bind, Except.bind]
    | decided right left lc rc test =>
      simp [planSuperset, (Runtime.observes_iff _ _ _).mp right, (Runtime.observes_iff _ _ _).mp left,
        (Snapshot.codesMembers_iff _ _ _).mp lc, (Snapshot.codesMembers_iff _ _ _).mp rc,
        (testsInclusion_iff _ _ _).mp test, bind, Except.bind, pure, Except.pure]
  · intro same
    subst out
    cases operand with
    | set right =>
      cases readRight : Runtime.readCell heap right with
      | error err =>
        simpa [planSuperset, readRight, bind, Except.bind] using
          PlansSuperset.operandFault (receiver := receiver) ((Runtime.observes_iff _ _ _).mpr readRight)
      | ok r =>
        obtain ⟨rhs, rf⟩ := r
        have hr := (Runtime.observes_iff _ _ _).mpr readRight
        cases readLeft : Runtime.readCell heap receiver with
        | error err =>
          simpa [planSuperset, readRight, readLeft, bind, Except.bind] using
            PlansSuperset.receiverFault hr ((Runtime.observes_iff _ _ _).mpr readLeft)
        | ok l =>
          obtain ⟨lhs, lf⟩ := l
          have hl := (Runtime.observes_iff _ _ _).mpr readLeft
          cases codesL : Snapshot.memberCodes Runtime.inputLimit lhs with
          | error err =>
            simpa [planSuperset, readRight, readLeft, codesL, bind, Except.bind] using
              PlansSuperset.receiverKeysFault hr hl ((Snapshot.codesMembers_iff _ _ _).mpr codesL)
          | ok leftCodes =>
            have lc := (Snapshot.codesMembers_iff _ _ _).mpr codesL
            cases codesR : Snapshot.memberCodes Runtime.inputLimit rhs with
            | error err =>
              simpa [planSuperset, readRight, readLeft, codesL, codesR, bind, Except.bind] using
                PlansSuperset.operandKeysFault hr hl lc ((Snapshot.codesMembers_iff _ _ _).mpr codesR)
            | ok rightCodes =>
              simpa [planSuperset, readRight, readLeft, codesL, codesR, bind, Except.bind, pure, Except.pure] using
                PlansSuperset.decided hr hl lc ((Snapshot.codesMembers_iff _ _ _).mpr codesR)
                  ((testsInclusion_iff _ _ _).mpr rfl)
    | _ => exact PlansSuperset.excluded (by intro _ h; cases h)

theorem supersetRuns_iff (state : State) (receiver : Address) (operand : Value) (out : Outcome Value) :
    SupersetRuns state receiver operand out ↔ supersetAt receiver operand state = out := by
  constructor
  · intro ran
    cases ran with
    | fault plan => simp [supersetAt, (plansSuperset_iff _ _ _ _).mp plan]
    | decided plan => simp [supersetAt, (plansSuperset_iff _ _ _ _).mp plan]
  · intro same
    subst out
    unfold supersetAt
    split
    · exact SupersetRuns.fault ((plansSuperset_iff _ _ _ _).mpr ‹_›)
    · exact SupersetRuns.decided ((plansSuperset_iff _ _ _ _).mpr ‹_›)

end Silmaril.Languages.Starlark.Lists.GoSet.Proofs
