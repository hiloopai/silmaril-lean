module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Compilation.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Verdict.Thms

/-! # Whole-input comparison at the literal output of opcode translation -/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (requestTypes)
open Identity (layout)

attribute [local instance] requestTypes

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0,0} κ} {Ψ : Type} [DecidableEq P.Instr] [DecidableEq Ψ]
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {lit : P.Instr → Option Bool}

/-- The literal compiler translation preserves the whole-input verdict.
The caller and its named register stores are unchanged, so both aggregate
seed checks are identical, including on failure. -/
theorem compareCallers_compileRenameOpcode
    (lower : Checked (P := P) (seed := seed) (names := names) registers source lit)
    (upper : Checked (P := P) (seed := seed) (names := names) registers target lit) (e : P.Instr ≃ Ψ)
    (configs configs' : ConfigurationEnumeration (layout slots))
    (replies : ReplyEnumeration (Recognize.signature P.Instr)) (replies' : ReplyEnumeration (Recognize.signature Ψ))
    (stores stores' : CallerStores V) (sel sel' : Tag → Bool) :
    letI : DecidableEq (renameSignature P e).Instr := inferInstanceAs (DecidableEq Ψ)
    compareCallers? (some lower) (some upper) configs replies stores stores' sel sel' =
      compareCallers? (some (lower.compileRenameOpcode e).val) (some (upper.compileRenameOpcode e).val)
        configs' replies' stores stores' sel sel' := by
  let _ : DecidableEq (renameSignature P e).Instr := inferInstanceAs (DecidableEq Ψ)
  exact (compareCallers_rebindOpcode_eq_iff (Q := renameSignature P e) e lower upper
    (lower.compileRenameOpcode e) (upper.compileRenameOpcode e)
    configs configs' replies replies' stores stores' stores stores' sel sel').mpr rfl

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
