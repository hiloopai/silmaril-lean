module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Compilation.Defs
public import Silmaril.Semantics.Reindex.Defs

/-! # Packed dispatcher sentences on the opcode bijection groupoid -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.Logic.Institution.Observational (Sentence)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Exits)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedEntry)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes)
open Identity (layout)

attribute [local instance] requestTypes

/-- A presentation of the existing directed coded sentence by its two
dispatcher profiles and their ordered exit selections. -/
structure OpcodeSentence (Φ : Type) (slots : List Bool) (k : Nat) where
  literals : Φ → Option Bool
  left : Profile slots literals k
  right : Profile slots literals k
  selectLeft : Tag → Bool
  selectRight : Tag → Bool

variable {Φ Ψ : Type} {slots : List Bool} {k : Nat}

def OpcodeSentence.coded (s : OpcodeSentence Φ slots k) : Sentence (CodedEntry Φ Bit (Exits (resultType k))) :=
  .le (s.left.codedEntry s.selectLeft) (s.right.codedEntry s.selectRight)

def OpcodeSentence.renameOpcode (s : OpcodeSentence Φ slots k) (e : Φ ≃ Ψ) : OpcodeSentence Ψ slots k :=
  ⟨s.literals ∘ e.symm, s.left.renameOpcode e, s.right.renameOpcode e, s.selectLeft, s.selectRight⟩

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K] {P : FlatInstitution.Signature.{0,0} κ}
  {seed : V} {names : Fin ((layout slots).length + 2) ≃ K} {registers : List V}
  {source target : CFG V K P.Instr} {lit : P.Instr → Option Bool}

/-- Use the two original installed profiles at the public typed interface. -/
def OpcodeSentence.ofChecked
    (l : Checked (P := P) (seed := seed) (names := names) registers source lit)
    (r : Checked (P := P) (seed := seed) (names := names) registers target lit)
    (selectLeft selectRight : Tag → Bool) : OpcodeSentence P.Instr slots registers.length :=
  ⟨lit, l.profile, r.profile, selectLeft, selectRight⟩

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
