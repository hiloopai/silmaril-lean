module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Flat.InstructionMap.Defs

/-! # Comparisons of checked flat programs at a common Bit interface -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL

variable {K m : Nat}

def Row.mapOpcode (f : Bool → Bool) : Row K m → Row K m
  | .jump j => .jump j
  | .ask op l r => .ask (f op) l r

def TableRTL.mapOpcode (f : Bool → Bool) (t : TableRTL K m) : TableRTL K m :=
  ⟨t.start, fun i => (t.row i).mapOpcode f⟩

namespace Flat

open Silmaril.Elgot.ITree (HandledTrace)
open Silmaril.Logic.ITree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution
  renaming Sentence → RetainedSentence, opcodeMap → opcode

universe w

/-- The two written entries are in the respective codes. Both programs
share one captured input Bit and the same ordered Bit exit interface. -/
structure Sentence where
  exits : Nat
  leftHeaders : Nat
  rightHeaders : Nat
  left : Code leftHeaders exits
  right : Code rightHeaders exits

def Sentence.Admitted (s : Sentence) : Prop :=
  (admit? s.left).isSome ∧ (admit? s.right).isSome

/-- Use the actual checker output as the readback of an admitted graph. -/
def read (g : Code K m) (h : (admit? g).isSome) : TableRTL K m :=
  (admit? g).get h

def Sentence.map (s : Sentence) (f : Bool → Bool) : Sentence :=
  ⟨s.exits, s.leftHeaders, s.rightHeaders, s.left.mapInstr (opcode f),
    s.right.mapInstr (opcode f)⟩

def Sentence.toNamed (s : Sentence) (h : s.Admitted) :
    Graph s.leftHeaders s.exits × Graph s.rightHeaders s.exits :=
  ((read s.left h.1).written, (read s.right h.2).written)

def Sentence.toSource (s : Sentence) (h : s.Admitted) : RetainedSentence :=
  ⟨s.exits, s.leftHeaders, s.rightHeaders, (read s.left h.1).direct, (read s.right h.2).direct⟩

def Sentence.check (s : Sentence) : Option Bool := compare? s.left s.right

noncomputable def Sentence.trace (s : Sentence) (b : Bool) :
    TraceInstitution.Sentence.{0,0} Source.Handled.signature :=
  translate s.left s.right b

/-- One handler, initial state and input Bit are shared by the two native
flat runs. This includes pending requests and exact positional returns. -/
def Sentence.Satisfies (M : Model.{0,w} Source.Handled.signature.toSignature) (s : Sentence) : Prop :=
  ∀ b x, M.initial x → ∀ p, HandledTrace M.step x (run s.left b) p →
    HandledTrace M.step x (run s.right b) p

end Flat
end Silmaril.Isotope.Bridge.RetainedBitRTL
