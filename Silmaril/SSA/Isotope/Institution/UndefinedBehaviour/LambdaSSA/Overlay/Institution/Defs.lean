module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.Defs
public import Silmaril.SSA.Isotope.Institution.LetCase.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Observational.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms

/-! # Decorated LambdaSSA rooms over fixed-type instruction signatures -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay

universe u v k

variable {Φ : Type u} {Ψ : Type v} {τ : Type k} [TypeFormers τ] [HasTy Φ τ] [HasTy Ψ τ]

def Region.mapInstr (f : Φ → Ψ) (types : InstructionMap.PreservesTypes (τ := τ) f) :
    {Γ L : List τ} → Region Φ Γ L → Region Ψ Γ L
  | _, _, .native r => .native ⟨r.val.mapInstr f, r.property.mapInstr f types⟩
  | _, _, .ub => .ub
  | _, _, .lsubst r k => .lsubst (r.mapInstr f types) (fun i => (k i).mapInstr f types)
  | _, _, .feedback r k => .feedback (r.mapInstr f types) (fun i => (k i).mapInstr f types)

end Silmaril.Isotope.LambdaSSA.UB.Overlay

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay.Institution

open CategoryTheory
open Silmaril.Logic.Institution (Room)
open Silmaril.Logic.Institution.Observational (Sentence)
open Silmaril.Isotope.Institution (InstrSig)
open Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedEntry CodedModel)
open Shape.Category.FiniteIteration.Syntax (Ty Payload StatePrimitives StateReply)

universe v

variable {ε : Type} {P Q : InstrSig Shape.Category.FiniteIteration.Syntax.Ty ε}
  {A : Shape.Category.FiniteIteration.Syntax.Ty} {L : List Shape.Category.FiniteIteration.Syntax.Ty}

theorem preservesTypes (f : P ⟶ Q) : InstructionMap.PreservesTypes
    (τ := Shape.Category.FiniteIteration.Syntax.Ty) (InstrSig.Hom.instr f) :=
  ⟨f.source, f.target⟩

/-- Relabel the actual overlay syntax and retain its independent capture decoder. -/
abbrev mapEntry (f : P ⟶ Q) (e : CodedEntry P.Instr A L) : CodedEntry Q.Instr A L :=
  ⟨e.capture, e.decode, e.region.mapInstr f.instr (preservesTypes f)⟩

/-- Pull back a typed handler through exact operand and reply type equalities. -/
def reductHandler (f : P ⟶ Q) {σ : Type v} (h : StatePrimitives Q.Instr σ) :
    StatePrimitives P.Instr σ :=
  fun op a s => cast (congrArg (fun B => StateReply B σ) (f.target op))
    (h (f.instr op) (cast (congrArg Payload (f.source op).symm) a) s)

abbrev reduct (f : P ⟶ Q) (M : CodedModel.{0,v} Q.Instr A) : CodedModel.{0,v} P.Instr A :=
  ⟨M.store, M.caller, reductHandler f M.handler⟩

/-- At a fixed typed caller and exit interface, the room uses the coded
deterministic models and the state-indexed fresh-top observation. -/
def room (A : Shape.Category.FiniteIteration.Syntax.Ty)
    (L : List Shape.Category.FiniteIteration.Syntax.Ty) (P : InstrSig Shape.Category.FiniteIteration.Syntax.Ty ε) :
    Room.{0,v + 1,v + 1} where
  Sen := Sentence (CodedEntry P.Instr A L)
  Mod := Cat.of (Discrete (CodedModel.{0,v} P.Instr A))
  Sat M s := M.as.Sat s

end Silmaril.Isotope.LambdaSSA.UB.Overlay.Institution
