module

public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Defs

@[expose] public section

namespace Silmaril.Cerberus.Core.MemoryTrace.IntSlot

open Dynamics
open Mem.Concrete hiding State

variable (file : Program) (labels : Labels) (id addr : Int)

/-- A typed primitive at its leaf, or a commit carrying that very request out of
an operand arena. In the latter case the schedule into the commit must still
be justified by the silent prefix. No label-only primitive constructor. -/
inductive Routed (op : Op) (old : Int) : State → State → Prop where
  | primitive {m m' : Mem.Concrete.State} {ann : List Annot} {stack : List Frame} :
    InitializedInt.Holds m id addr old →
    Step file labels false ((op.ready id addr ann stack).at m) (some op.label)
      ((op.returned old addr stack).at m') →
    InitializedInt.Holds m' id addr (op.next old) →
    Routed op old ((op.ready id addr ann stack).at m) ((op.returned old addr stack).at m')
  | commit {s t : State} {i : Nat} {pending : List (Nat × (Control × List Frame))}
      {done : List (Nat × (Val × List Access))} {stack : List Frame} :
    Routed op old s t →
    Step file labels false
      ⟨.interleave done (pending ++ [(i,s.control,s.stack)]), stack, s.memory⟩ none
      ⟨.commitMemory op.label t.memory (.interleave done (pending ++ [(i,t.control,t.stack)])), stack, s.memory⟩ →
    Routed op old
      ⟨.commitMemory op.label t.memory (.interleave done (pending ++ [(i,t.control,t.stack)])), stack, s.memory⟩
      ⟨.interleave done (pending ++ [(i,t.control,t.stack)]), stack, t.memory⟩

/-- The exact state/value-indexed silent links on either side of one typed
primitive. Branching can choose a new endpoint from the actual read value;
there is no claim of the same continuation for hypothetical old values. -/
structure LinkedStep (op : Op) (old : Int) (s t : State) : Prop where
  split : ∃ before after, Local file labels false s [] before ∧
    Routed file labels id addr op old before after ∧ Local file labels false after [] t

/-- Scheduled links after erasing occurrence tags. This carries silent links
and leaf requests, not an assumed Raw run or assumed list of readouts. -/
inductive RoutedPlan : State → Int → List Op → State → Prop where
  | nil {s : State} {old : Int} : InitializedInt.Holds s.memory id addr old → RoutedPlan s old [] s
  | silent {s t u : State} {old : Int} {ops : List Op} :
    InitializedInt.Holds s.memory id addr old → Local file labels false s [] t →
    RoutedPlan t old ops u → RoutedPlan s old ops u
  | cons {s t u : State} {old : Int} {op : Op} {ops : List Op} :
    InitializedInt.Holds s.memory id addr old → LinkedStep file labels id addr op old s t →
    RoutedPlan t (op.next old) ops u → RoutedPlan s old (op :: ops) u

/-- Generic replay evidence with typed routed operations and actual read
observations, preserving the older direct-primitive `Replay` interface. -/
inductive RoutedReplay : State → Int → List Op → List Int → State → Int → Prop where
  | nil {s : State} {old : Int} : InitializedInt.Holds s.memory id addr old → RoutedReplay s old [] [] s old
  | silent {s t u : State} {old final : Int} {ops : List Op} {obs : List Int} :
    InitializedInt.Holds s.memory id addr old → Local file labels false s [] t →
    RoutedReplay t old ops obs u final → RoutedReplay s old ops obs u final
  | cons {s t u : State} {old final : Int} {op : Op} {ops : List Op} {obs : List Int} :
    InitializedInt.Holds s.memory id addr old → LinkedStep file labels id addr op old s t →
    RoutedReplay t (op.next old) ops obs u final → RoutedReplay s old (op :: ops) (op.observe old ++ obs) u final

end Silmaril.Cerberus.Core.MemoryTrace.IntSlot
