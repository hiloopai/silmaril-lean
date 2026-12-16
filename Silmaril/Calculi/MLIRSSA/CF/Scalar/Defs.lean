module

public import Silmaril.Calculi.MLIRSSA.CF.Institution.Thms
public import Silmaril.SSA.MLIRSSA.CF.Enumeration.Thms
public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Institution.Thms

/-! The concrete scalar-loop MLIR institution and its two kinds of sentences. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF.Scalar

open MLIR.Arith (Width)
open SSA.SeaOfNodes.Loop.MLIR.CF (TargetOp evalOp)
open SSA.SeaOfNodes.Loop.MLIR.CF.Institution (Profile TargetProgram TargetSentence)
open CategoryTheory Logic.Institution

/-- The header and exit always occupy different slots. This also handles
a bank of latches, including a singleton matching the return width. -/
def bankNames (A : List Width) (w : Width) :
    Relabel (SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Label A w) (Label [A, [w]]) := fun _ =>
  { toFun | .header => .head | .exit => .tail .head
    invFun | .head => .header | .tail .head => .exit | .tail (.tail l) => nomatch l
    left_inv := by intro l; cases l <;> rfl
    right_inv := by rintro (_ | (_ | l)) <;> first | rfl | exact nomatch l }

abbrev boundary (B : Profile) : Interface := ⟨B.inputs, [B.result]⟩

def program {B : Profile} (g : TargetProgram B) : Program TargetOp (boundary B) :=
  ⟨_, (bankNames [B.carried] B.result).cfg g⟩

def model : Model TargetOp := ⟨evalOp⟩

inductive Sentence (p : Presentation) (B : Profile) where
  | equation (lhs rhs : p.Code TargetOp (boundary B))
  | terminates (g : p.Code TargetOp (boundary B))

/-- Universal return and equality of finite exits give different observations. -/
def holds {p : Presentation} {B : Profile} : Sentence p B → Prop
  | .equation a b => p.observe model a = p.observe model b
  | .terminates r => ∀ x, ∃ y, p.observe model r x 0 (wordPacket evalOp (R := [B.result]) y)

def room (p : Presentation) (B : Profile) : Room.{0,0,0} :=
  ⟨Sentence p B, Cat.of (Discrete Unit), fun _ => holds⟩

noncomputable def translate (p : Presentation) {B : Profile} : TargetSentence B → Sentence p B
  | .equation a b => .equation (p.compile (program a)) (p.compile (program b))
  | .terminates g => .terminates (p.compile (program g))

end Silmaril.MLIRSSA.CF.Scalar
