module

public import Silmaril.Calculi.SSABridge.TypedParallel.Defs
public import Silmaril.Calculi.SSABridge.Trees.Defs
public import Silmaril.SSA.Isotope.Institution.Parallel.Thms

/-! # Model-specific ghost instructions for Neel Krishnaswami's regions

The opcode contains the assertion. Its argument is an ordinary value,
the tuple of the variables in scope where the assertion was written.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Parallel

open Isotope.Institution (InstrSig)
open Isotope.Semantics (InstructionModel)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)

/-- Left-associated product, starting with unit. -/
def tupleTy : SSA.Ctx S → S.Ty
  | [] => .unit
  | A :: Γ => .prod (tupleTy Γ) A

/-- Capture exactly the current context. -/
def tuple : (Γ : SSA.Ctx S) → SSA.Tm S .pure Γ (tupleTy Γ)
  | [] => .unit
  | _ :: Γ => .pair (tuple Γ).wk (.var .z)

def unpack : (Γ : SSA.Ctx S) → I.ty (tupleTy Γ) → I.env Γ
  | [], _ => .unit
  | _ :: Γ, x => (unpack Γ x.1, x.2)

/-- Guards and allocation are separate from the ordinary instruction set. -/
inductive FullOp where
  | base (f : Op S)
  | ghost {Γ A} (g : Ghost I Γ A)

instance : HasTy (FullOp I) (Ty S.Base) where
  src
    | .base f => instrSrc f
    | .ghost (Γ := Γ) _ => typeCode (tupleTy Γ)
  trg
    | .base f => instrTrg f
    | .ghost (A := A) _ => typeCode A

instance : HasEff (FullOp I) Bool where
  eff
    | .base f => instrEff f
    | .ghost _ => true

abbrev extended : Signature S := InstrSig.mk (FullOp I)

/-- Reuse the native signature morphism and its preservation of exact typing. -/
def inclusion : InstrSig.Hom (original S) (extended I) :=
  ⟨.base, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

def inject {Γ : SSA.Ctx S} {A : S.Ty} (a : Typed (original S) Γ A) : Typed (extended I) Γ A :=
  ⟨_, a.typing.mapInstr (inclusion I)⟩

def enriched : Encoder I (extended I) where
  base := inject I
  ghost {Γ} {_} g :=
    some ⟨_, .op (f := FullOp.ghost g) (inject I ⟨_, parDerivation (tuple Γ)⟩).typing⟩

noncomputable def fullInstructions : InstructionModel (Ty.denote I.base) (FullOp I) I.T where
  eval
    | .base f, x => (instructions I).eval f x
    | .ghost (Γ := Γ) g, x =>
      packTree I (g.tree I (unpack I Γ (cast (carrier I (tupleTy Γ)).symm x)))

/-- Run typed native code and return the tree over the original result carrier. -/
noncomputable def run {Γ : SSA.Ctx S} {A : S.Ty} (a : Typed (extended I) Γ A) (γ : I.env Γ) :
    I.T (I.ty A) :=
  cast (congrArg I.T (carrier I A)).symm (evalWith I (fullInstructions I) a.typing (environment I γ))

end Silmaril.Calculi.SSABridge.Parallel
