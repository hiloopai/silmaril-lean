module

public import Silmaril.Logic.Halting.Institution.Defs
public import Silmaril.Project.Core.Defs

/-! # Halting at successfully parsed artifacts

A format supplies syntax. The caller supplies a typed problem whose program
has that syntax. A successful parse need not establish any further premises of
the computation, such as well-typed inputs or a ready module instance.
-/

@[expose] public section

namespace Silmaril.Project.Format

open Silmaril.Logic.Halting

universe u

variable {T U : ArtifactType} {V : Type} {P : Type u}

/-- An artifact paired with a native problem for the program it parses. -/
structure ParsedProblem (F : Format T V) (program : P → V) where
  artifact : T.Carrier
  problem : P
  parses : F.parse artifact = some (program problem)

/-- Present the same native problem in another format when its artifact parses to
the same program. The input and execution context remain part of the problem. -/
def ParsedProblem.reencode {F : Format T V} {G : Format U V} {program : P → V}
    (p : ParsedProblem F program) (artifact : U.Carrier)
    (parses : G.parse artifact = some (program p.problem)) : ParsedProblem G program :=
  ⟨artifact, p.problem, parses⟩

/-- Interpret successfully parsed artifacts using the supplied native computation. -/
def haltingComputation (F : Format T V) (program : P → V) (C : Computation.{u, 0} P) :
    Computation.{u, 0} (ParsedProblem F program) :=
  C.reduct ParsedProblem.problem

/-- The model of a format with an interpretation of its successfully parsed artifacts. -/
def haltingFamily (F : Format T V) (program : P → V) (C : Computation.{u, 0} P) : ModelFamily.{u} :=
  ModelFamily.single (F.haltingComputation program C)

/-- Lift an artifact notation into the native model by forgetting the artifact
and retaining its typed problem. -/
def haltingTransport (F : Format T V) (program : P → V) (C : Computation.{u, 0} P) :
    Transport (F.haltingFamily program C) (ModelFamily.single C) :=
  ⟨ParsedProblem.problem, id, fun _ _ => Iff.rfl⟩

end Silmaril.Project.Format
