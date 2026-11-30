module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Defs

/-! Typed Φ signature changes and the paired signatures for realized CF emissions. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex

open CategoryTheory Silmaril.Logic.Institution
open CF.Institution (Profile)
open SeaOfNodes.MLIR.Lowering (OpcodeMap)
open Silmaril.MLIR.Pure (Eval OpSignature)

/-- Reduce a primitive evaluator by precomposition with the typed opcode map. -/
def reduct {Op Op' : OpSignature} (f : OpcodeHom Op Op') (eval : Eval Op') : Eval Op :=
  fun op args => eval (f op) args

/-- A typed opcode family with an admissible class of primitive evaluators. -/
structure Signature where
  op : OpSignature
  admits : Eval op → Prop

/-- The unrestricted Φ signature admits every total evaluator of its opcodes. -/
def Signature.unrestricted (Op : OpSignature) : Signature := ⟨Op, fun _ => True⟩

abbrev Model (S : Signature) := { eval : Eval S.op // S.admits eval }

/-- An opcode map whose reduct takes admissible target models to admissible source models. -/
structure Signature.Hom (S T : Signature) where
  opcode : OpcodeHom S.op T.op
  admits_reduct : ∀ m : Model T, S.admits (reduct opcode m.val)

instance : Category.{0} Signature where
  Hom := Signature.Hom
  id _ := ⟨fun op => op, Subtype.property⟩
  comp f g := ⟨fun op => g.opcode (f.opcode op), fun m => f.admits_reduct ⟨_, g.admits_reduct m⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Every typed opcode map induces an arrow of unrestricted Φ signatures. -/
def Signature.Hom.unrestricted {Op Op' : OpSignature} (f : OpcodeHom Op Op') :
    Signature.unrestricted Op ⟶ Signature.unrestricted Op' :=
  ⟨f, fun _ => trivial⟩

variable {S T : Signature}

def Model.reduct (f : S ⟶ T) (m : Model T) : Model S :=
  ⟨Reindex.reduct f.opcode m.val, f.admits_reduct m⟩

def reductFunctor (f : S ⟶ T) : Discrete (Model T) ⥤ Discrete (Model S) :=
  Discrete.functor fun m => Discrete.mk (m.reduct f)

/-- Equations and universal termination use the typed Φ runner at finite block fuel. -/
def room (B : Profile) (S : Signature) : Room.{0, 0, 0} where
  Sen := Sentence B S.op
  Mod := Cat.of (Discrete (Model S))
  Sat m s := s.Holds m.as.val

/-- Pair a realized CF signature with an emission into a typed Φ opcode family. -/
structure Emission where
  source : CF.Institution.Signature
  op : OpSignature
  emit : OpcodeMap source.left.op op

/-- An arrow consists of a realization-preserving CF relabelling and an independent
Φ relabelling, with the square checked at primitive opcodes. -/
structure Emission.Hom (A B : Emission) where
  source : A.source ⟶ B.source
  opcode : OpcodeHom A.op B.op
  realizes : @Realizes A.op B.op A.source.left B.source.left opcode source.left A.emit B.emit

instance : Category.{0} Emission where
  Hom := Emission.Hom
  id _ := ⟨𝟙 _, fun op => op, fun _ => rfl⟩
  comp f g := ⟨f.source ≫ g.source, fun op => g.opcode (f.opcode op), fun op =>
    (congrArg (fun sym => g.opcode sym) (f.realizes op)).trans (g.realizes (f.source.left.opcode op))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Project the paired category onto the realized CF signatures. -/
def Emission.sourceFunctor : Emission ⥤ CF.Institution.Signature where
  obj A := A.source
  map f := f.source
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On the matched Φ side, each model implements CF's interpretation of the emitted primitives. -/
def Emission.target (A : Emission) : Signature :=
  ⟨A.op, Interprets A.source A.emit⟩

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex
