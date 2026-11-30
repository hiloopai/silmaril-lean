module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes)
open Identity (layout)

attribute [local instance] requestTypes

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P Q : FlatInstitution.Signature.{0,0} κ} {slots : List Bool} {seed : V}
  {names : Fin ((layout slots).length + 2) ≃ K} {registers : List V}
  {left right : CFG V K P.Instr} {lit : P.Instr → Option Bool}

private theorem accepts_iff [DecidableEq P.Instr]
    (l : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers left lit)
    (r : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers right lit)
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
    (stores stores' : CallerStores V) (sel sel' : Tag → Bool)
    (known : compareCallers? (some l) (some r) configs replies stores stores' sel sel' ≠ none) :
    compareCallers? (some l) (some r) configs replies stores stores' sel sel' = some true ↔
      ∀ M : CodedModel.{0,0} P.Instr Bit, M.Sat (refinementSentence l r sel sel') := by
  refine ⟨compareCallers_satisfies l r configs replies stores stores' sel sel', ?_⟩
  intro valid
  cases verdict : compareCallers? (some l) (some r) configs replies stores stores' sel sel' with
  | none => exact (known verdict).elim
  | some answer =>
    cases answer with
    | true => rfl
    | false =>
      obtain ⟨c, handler, _, fails, _⟩ :=
        compareCallers_countermodel l r configs replies stores stores' sel sel' verdict
      exact (fails (valid ⟨_, c, handler⟩)).elim

variable [DecidableEq P.Instr] [DecidableEq Q.Instr]
  (e : P.Instr ≃ Q.Instr)
  (l : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers left lit)
  (r : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers right lit)
  (l' : l.OpcodeRebinding (Q := Q) e) (r' : r.OpcodeRebinding (Q := Q) e)
  (configs configs' : ConfigurationEnumeration (layout slots))
  (replies : ReplyEnumeration (Recognize.signature P.Instr)) (replies' : ReplyEnumeration (Recognize.signature Q.Instr))
  (stores stores' renamedStores renamedStores' : CallerStores V) (sel sel' : Tag → Bool)

local notation "oldVerdict" => compareCallers? (some l) (some r) configs replies stores stores' sel sel'
local notation "newVerdict" =>
  compareCallers? (some l'.val) (some r'.val) configs' replies' renamedStores renamedStores' sel sel'
local notation "oldSeeds" => (seedsMatch seed stores && seedsMatch seed stores')
local notation "newSeeds" => (seedsMatch seed renamedStores && seedsMatch seed renamedStores')

theorem verdict_eq_iff : oldVerdict = newVerdict ↔ oldSeeds = newSeeds := by
  have oldNone : oldVerdict = none ↔ oldSeeds = false := by
    cases h : oldSeeds <;> simp [compareCallers?, h]
  have newNone : newVerdict = none ↔ newSeeds = false := by
    cases h : newSeeds <;> simp [compareCallers?, h]
  refine ⟨fun eq => ?_, fun agree => ?_⟩
  · have sameNone : oldVerdict = none ↔ newVerdict = none := by rw [eq]
    have sameFalse := oldNone.symm.trans (sameNone.trans newNone)
    cases a : oldSeeds <;> cases b : newSeeds <;> simp_all
  · cases ready : oldSeeds with
    | false => rw [oldNone.mpr ready, newNone.mpr (agree.symm.trans ready)]
    | true =>
      have oldKnown : oldVerdict ≠ none := fun h => by
        have no := oldNone.mp h
        rw [ready] at no
        cases no
      have newKnown : newVerdict ≠ none := fun h => by
        have no := newNone.mp h
        rw [← agree, ready] at no
        cases no
      have allModels :
          (∀ M : CodedModel.{0,0} P.Instr Bit, M.Sat (refinementSentence l r sel sel')) ↔
            ∀ M : CodedModel.{0,0} Q.Instr Bit, M.Sat (refinementSentence l'.val r'.val sel sel') := by
        refine ⟨fun valid M => ?_, fun valid M => ?_⟩
        · exact (refinementSentence_rebindOpcode_iff e configs l r l' r' sel sel' M).mpr (valid (reduct e M))
        · let renamed := reduct e.symm M
          have sat := (refinementSentence_rebindOpcode_iff e configs l r l' r' sel sel' renamed).mp (valid renamed)
          exact reduct_inverse e M ▸ sat
      have sameTrue := (accepts_iff l r configs replies stores stores' sel sel' oldKnown).trans
        (allModels.trans (accepts_iff l'.val r'.val configs' replies' renamedStores renamedStores' sel sel' newKnown).symm)
      cases old : oldVerdict with
      | none => exact (oldKnown old).elim
      | some a =>
        cases new : newVerdict with
        | none => exact (newKnown new).elim
        | some b =>
          apply congrArg some
          apply Bool.eq_iff_iff.mpr
          simpa only [old, new, Option.some.injEq] using sameTrue

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode
