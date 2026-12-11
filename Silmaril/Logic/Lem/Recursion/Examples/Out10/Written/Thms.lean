module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Read
public import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Out10.Written.Schedule

/-! # Substitution and reduction in the same target model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Written
open Core Elaboration
variable {t : Surface.Target} {p : Standard.Prepared t} {fs : List Surface.File}
  {b : DevelopmentWith (rules p) p.types fs} (a : Site p b)

/-- Recover the two readings from the scheduled jobs. No assumptions
about the reader outcome or about imported claims are required. -/
theorem scheduled : Describes a (Development.runtime b.world) :=
  Proofs.scheduled a

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : Development.Target.EquationCompiler c)

/-- The target must solve the translated definitions and agree only on
the primitive inputs. Its two source readings are then forced. -/
theorem at_inputs (X : B.Mod (c.sig b.world.frag)) (eqs : E.Solves b.files.extension X)
    (inputs : (c.mod _ X).reduct (Standard.VerifiedTargets.includeImports b.files.extension) =
      (Development.runtime b.world).reduct (Standard.VerifiedTargets.includeImports b.files.extension)) :
    Describes a (c.mod _ X) :=
  (congrArg (Describes a) ((E.runtime_iff b X).mpr ⟨eqs, inputs⟩)).mpr (scheduled a)

/-- A simultaneous model exists without an assumption of totality or
a successful print of either backend. -/
def Joint : Prop :=
  ∃ X : B.Mod (c.sig b.world.frag),
    E.Solves b.files.extension X ∧ c.mod _ X = Development.runtime b.world ∧ Describes a (c.mod _ X)

theorem joint (cover : c.ModelExpansive) : Joint a E := by
  obtain ⟨X, hx⟩ := cover b.world.frag (Development.runtime b.world)
  exact ⟨X, ((E.runtime_iff b X).mp hx).1, hx, (congrArg (Describes a) hx).mpr (scheduled a)⟩

theorem hol4 (V : HOL4.FromLem.Family.Supply) : Joint a (Development.Target.hol4 V) :=
  joint a _ (HOL4.FromLem.Family.lower_modelExpansive V)

theorem isabelle : Joint a Development.Target.isabelle :=
  joint a _ ToIsabelle.modelExpansive

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Written
