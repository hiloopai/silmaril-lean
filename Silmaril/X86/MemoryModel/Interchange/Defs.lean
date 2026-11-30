module

public import Silmaril.X86.MemoryModel.Lattice.Defs
public import Silmaril.X86.MemoryModel.Tso.Defs

/-!
# Phase order for finite memory-model executions

For labelled paths, stage order cuts a schedule between two interleavings.
For axiomatic RA, a phase assignment adds ordering edges to a fixed candidate.
The second construction is a consistency restriction over candidates, with
the same events and communication as in the original RA predicate.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.Interchange

open Silmaril.Memory (Execution shuffles)
open Silmaril.X86.MemoryModel.Axiomatic

universe u v

/-- Endpoint-sensitive version of the repository's binary shuffle execution. -/
def Interleaved {S : Type u} {L : Type v} (step : S → L → S → Prop)
    (initial : S) (left right : List L) (final : S) : Prop :=
  ∃ trace ∈ shuffles left right, Execution step initial trace final

/-- Both first fragments issue before either second fragment. The intermediate
state is the whole model state, including any pending stores. -/
def Staged {S : Type u} {L : Type v} (step : S → L → S → Prop)
    (initial : S) (left₁ right₁ left₂ right₂ : List L) (final : S) : Prop :=
  ∃ middle, Interleaved step initial left₁ right₁ middle ∧
    Interleaved step middle left₂ right₂ final

/-- RA with an explicit phase order on a fixed candidate. Each earlier-phase
unit precedes every later-phase unit in the augmented happens-before graph.
Use the same phase for all units of a split access and for the halves of any
locked instruction treated as one fragment event. -/
def RaStaged (phase : Ev → Nat) (x : Exec) : Prop :=
  let edges := x.thinAir.union (fun a b => decide (phase (x.ev a) < phase (x.ev b)))
  x.atomicB = true ∧ BRel.Acyclic x.uniproc ∧ BRel.Acyclic edges ∧
    ∀ a b, Relation.TransGen edges.Holds a b → x.com b a = false

end Silmaril.X86.MemoryModel.Interchange
