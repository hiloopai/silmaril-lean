module

public import Silmaril.SSA.CompiledInstitution.Thms
public import Silmaril.Calculi.SSABridge.Relational.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Defs

/-!
# Images of Neel Krishnaswami's λ_iter in LetIter and λSSA

These are new Silmaril comparisons using SSABridge. The two sides of
a target equation carry actual native code and propositional evidence
of admissibility. Models evaluate the code without reading it back.
-/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution

open _root_.SSA (Sig Eff Ctx)
open CalculusInstitution (Language Equation SigMap)
open Calculi.SSABridge (Op toIter toRegion)
open Calculi.SSABridge.Relational (Atom step environment)
open Isotope (Value)
open Isotope.Morphism.SSAIter (envOfBound)

abbrev Index (S : Sig) := Ctx S × S.Ty
abbrev Iter (S : Sig) (n : Nat) := Isotope.LetIter.LocallyNameless.Tm Empty (Op S) n
abbrev Region (S : Sig) := Isotope.LambdaSSA.Region (Op S)

variable {S T : Sig} {ε : Eff}

def opcode (f : SigMap S T) : Op S → Op T
  | .pure p => .pure (f.pop p)
  | .imp e => .imp (f.eop e)

def reindex (f : SigMap S T) (j : Index S) : Index T := (f.ctx j.1, f.ty j.2)

inductive Backend where
  | iter
  | region

namespace Backend

variable (b : Backend) {j : Index S}

def Code (b : Backend) (S : Sig) (j : Index S) : Type :=
  match b with
  | .iter => Iter S j.1.length
  | .region => Region S

def emit (a : _root_.SSA.Tm S ε j.1 j.2) : b.Code S j :=
  match b with
  | .iter => toIter a
  | .region => toRegion a

/-- An exact image. Typing alone is insufficient to characterize
the CPS region syntax. No source witness is stored as data. -/
abbrev Side (b : Backend) (ε : Eff) (S : Sig) (j : Index S) :=
  Set.range (b.emit (ε := ε) (j := j))

abbrev language (b : Backend) (ε : Eff) : Language Sig where
  Judgment := Index
  Term {S} j := b.Side ε S j

abbrev Target (b : Backend) (ε : Eff) (S : Sig) := Equation (b.language ε) S

def compile (e : Source ε S) : b.Target ε S :=
  ⟨e.judgment, ⟨b.emit e.lhs, e.lhs, rfl⟩, ⟨b.emit e.rhs, e.rhs, rfl⟩⟩

/-- Relabel the instructions of actual target syntax. Type substitution
preserves the number of positional slots even when it identifies sorts. -/
def relabel (f : SigMap S T) : b.Code S j → b.Code T (reindex f j) :=
  match b with
  | .iter => fun a => cast (congrArg (Iter T) (List.length_map (f := f.ty) (as := j.1)).symm)
      (a.mapInstr (opcode f))
  | .region => fun r => r.mapInstr (opcode f)

universe u

/-- The LetIter return corresponds to exit zero. Observe all labels and
runtime values, including malformed ones, on every typed input. -/
def exits (M : Model.{u} S) :
    b.Code S j → M.interp.ctx j.1 → Nat → Value (Atom M.interp) → Prop :=
  match b with
  | .iter => fun a d l v => l = 0 ∧
      Isotope.LetIter.Semantics.Eval (step M.interp) Empty.elim (environment M.interp j.1 d) a () v ()
  | .region => fun r d l v => Isotope.LambdaSSA.Semantics.Region.Eval (step M.interp)
      (envOfBound (environment M.interp j.1 d)) r () l v ()

def test (M : Model.{u} S) (e : b.Target ε S) : Prop :=
  ∀ d l v, b.exits M e.lhs.val d l v ↔ b.exits M e.rhs.val d l v

end Backend
end Silmaril.SSA.CompiledInstitution
