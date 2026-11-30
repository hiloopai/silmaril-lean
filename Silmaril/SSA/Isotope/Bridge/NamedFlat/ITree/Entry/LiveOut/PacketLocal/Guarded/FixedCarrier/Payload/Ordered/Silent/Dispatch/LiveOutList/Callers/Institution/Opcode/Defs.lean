module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Flat.InstructionMap.Defs

/-! # Bijective opcode relabelling at the checked constructor-Bit interface -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open Recognize (Bit requestTypes)
open Identity (layout)

attribute [local instance] requestTypes

universe v

variable {Φ Ψ : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat}

/-- Transport the named compiler's instruction types and effects along the
same bijection used to relabel its written opcodes. -/
def renameSignature {κ : Type 1} (P : FlatInstitution.Signature.{0,0} κ) (e : P.Instr ≃ Ψ) :
    FlatInstitution.Signature.{0,0} κ where
  Instr := Ψ
  hasTy := ⟨P.hasTy.src ∘ e.symm, P.hasTy.trg ∘ e.symm⟩
  hasEff := ⟨P.hasEff.eff ∘ e.symm⟩

/-- Every request in this profile has the same exact operand and ordered
reply types. Pull back the handler on opcodes with its caller and store fixed. -/
abbrev reduct (e : Φ ≃ Ψ) (M : CodedModel.{0,v} Ψ Bit) : CodedModel.{0,v} Φ Bit :=
  ⟨M.store, M.caller, fun f a s => M.handler (e f) a s⟩

def Terminal.renameOpcode (e : Φ ≃ Ψ) {A : Syntax.Ty} {n : Nat} {avail : Available A n} :
    Terminal lit k avail → Terminal (lit ∘ e.symm) k avail
  | .finish tag reads => .finish tag reads
  | .write f bit eq body => .write (e f) bit (by simpa only [Function.comp_apply, e.symm_apply_apply] using eq)
      (body.renameOpcode e)

def Row.renameOpcode (e : Φ ≃ Ψ) {R : List Syntax.Ty} {A : Syntax.Ty} :
    Row R A lit k → Row R A (lit ∘ e.symm) k
  | .terminal body => .terminal (body.renameOpcode e)
  | .transfer (.base (.jump target types)) _ _ =>
    .transfer (.base (.jump target types)) rfl trivial
  | .transfer (.base (.request f types routes)) _ _ =>
    .transfer (.base (.request (e f) types routes)) rfl trivial
  | .transfer (.base (.ret ..)) h _ => nomatch h
  | .transfer (.bitCase types f b left right) _ agrees =>
    .transfer (.bitCase types (e f) b left right) rfl
      (by simpa only [PacketDispatch.Row.Agrees, Function.comp_apply, e.symm_apply_apply] using agrees)

def Profile.renameOpcode (p : Profile slots lit k) (e : Φ ≃ Ψ) : Profile slots (lit ∘ e.symm) k :=
  fun i => (p i).renameOpcode e

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K] {P Q : FlatInstitution.Signature.{0,0} κ}
  {seed : V} {names : Fin ((layout slots).length + 2) ≃ K} {registers : List V}
  {source : CFG V K P.Instr} {literals : P.Instr → Option Bool}

/-- A separate exact admission for the literally relabelled source, with
the translated profile installed at the same public interface. -/
abbrev Checked.OpcodeRebinding
    (ck : Checked (P := P) (seed := seed) (names := names) registers source literals) (e : P.Instr ≃ Q.Instr) :=
  {ck' : Checked (P := Q) (seed := seed) (names := names) registers (source.mapOp e) (literals ∘ e.symm) //
    ck'.profile = ck.profile.renameOpcode e}

/-- Check the translated profile against the separately admitted, literally
renamed named table. Return the exact profile only on reconstruction and
numbering success. -/
def Checked.rebindOpcode? [DecidableEq Q.Instr]
    (ck : Checked (P := P) (seed := seed) (names := names) registers source literals) (e : P.Instr ≃ Q.Instr)
    (target : Admission Q (Recognize.numberedInterface seed names) (fields registers) (source.mapOp e)) :
    Option (ck.OpcodeRebinding (Q := Q) e) :=
  (Recognize.checkNumberedReadback target (fun _ => some ()) (fun _ : Unit => (ck.profile.renameOpcode e).expected)).map
    fun ⟨_, exactReadback⟩ => ⟨⟨target, ck.profile.renameOpcode e, exactReadback⟩, rfl⟩

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
