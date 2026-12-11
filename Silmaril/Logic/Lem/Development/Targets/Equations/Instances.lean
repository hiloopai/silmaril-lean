module

public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.ToIsabelle.Equations
public import Silmaril.Logic.HOL4.FromLem.Basic.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Generated.Thms

/-! # Equation compilers for the three existing coherent target institutions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Development.Target
open Core

noncomputable def hol4 (V : HOL4.FromLem.Family.Supply) : EquationCompiler (HOL4.FromLem.Family.lower V) where
  emit x y := HOL4.FromLem.Basic.comparison (V _) x y
  sat N x y := (HOL4.FromLem.Basic.comparison_iff (V _) x y N.terms).trans
    (Lem.ToHOL.equation_holds_iff N x y).symm

def isabelle : EquationCompiler ToIsabelle.comorphism where
  emit x y := ToIsabelle.Judgment.ofAssertion (ToIsabelle.comparison x y)
  sat N x y := (ToIsabelle.comparison_iff x y (ToIsabelle.restrict N).terms).trans
    (Lem.ToHOL.equation_holds_iff (ToIsabelle.restrict N) x y).symm

/-- Read either list of the internal compiler directly in the shallow Lean semantics. -/
theorem holds_shallow_iff {F} (M : Interpretation F) (q : Lem.ToHOL.family.Assertion F) :
    Lem.ToHOL.family.holds M q ↔
      ∀ δ, q.sentence.shallow (q.binding.model M.terms δ) :=
  forall_congr' fun _ => Institution.Metatheory.HOL.sat_iff_shallow _ _

variable {t reg w fs} (b : Elaboration.Build t reg w fs)

/-- Deep sequent syntax with a binding for the shallow standard interpretation. -/
def compileHOL : Compilation (Lem.ToHOL.family.Assertion b.world.frag) :=
  Compilation.compile b Lem.ToHOL.equation Lem.ToHOL.sentence

/-- Qualified monomorphic components with the original schematic bindings. -/
def compileHOL4 (V : HOL4.FromLem.Family.Supply := HOL4.FromLem.Family.generated) :
    Compilation (HOL4.FromLem.Family.family.Assertion b.world.frag) :=
  Compilation.compile b (fun x y => HOL4.FromLem.Basic.comparison (V _) x y) (HOL4.FromLem.Family.sentence V)

/-- Closed Pure judgments in the Isabelle/HOL rooms. -/
def compileIsabelle : Compilation (ToIsabelle.Judgment b.world.frag) :=
  Compilation.compile b (fun x y => ToIsabelle.Judgment.ofAssertion (ToIsabelle.comparison x y)) ToIsabelle.translate

theorem compileHOL_eq : compileHOL b = ⟨hol.equations b.files.extension, goals Lem.ToHOL.lower b⟩ := rfl

theorem compileHOL4_eq (V : HOL4.FromLem.Family.Supply) :
    compileHOL4 b V = ⟨(hol4 V).equations b.files.extension, goals (HOL4.FromLem.Family.lower V) b⟩ := rfl

theorem compileIsabelle_eq :
    compileIsabelle b = ⟨isabelle.equations b.files.extension, goals ToIsabelle.comorphism b⟩ := rfl

/-- For any checked file or batch, all equations hold. Every goal is
read in the same family of shallow standard HOL models. -/
theorem compileHOL_correct :
    (∀ row ∈ (compileHOL b).equations, Lem.ToHOL.family.holds (runtime b.world) row.2) ∧
    ((∀ row ∈ (compileHOL b).goals, Lem.ToHOL.family.holds (runtime b.world) row.2) ↔
      ∀ q ∈ b.obligations, q.body.sentence.holds (runtime q.origin)) := by
  obtain ⟨hs, hi⟩ := (hol.runtime_iff b (runtime b.world)).mp rfl
  exact ⟨hs, hol.runtime_goals_at b _ hs hi⟩

/-- All components are induced from the same table, for any separated vocabulary. -/
theorem compileHOL4_correct (V : HOL4.FromLem.Family.Supply) :
    (∀ row ∈ (compileHOL4 b V).equations, HOL4.FromLem.Family.family.holds (runtime b.world) row.2) ∧
    ((∀ row ∈ (compileHOL4 b V).goals, HOL4.FromLem.Family.family.holds (runtime b.world) row.2) ↔
      ∀ q ∈ b.obligations, q.body.sentence.holds (runtime q.origin)) := by
  obtain ⟨hs, hi⟩ := ((hol4 V).runtime_iff b (runtime b.world)).mp rfl
  exact ⟨hs, (hol4 V).runtime_goals_at b _ hs hi⟩

/-- Encode the table once. Its restriction recovers the checked runtime. -/
theorem compileIsabelle_correct :
    (∀ row ∈ (compileIsabelle b).equations, row.2.holds (ToIsabelle.expand (runtime b.world))) ∧
    ((∀ row ∈ (compileIsabelle b).goals, row.2.holds (ToIsabelle.expand (runtime b.world))) ↔
      ∀ q ∈ b.obligations, q.body.sentence.holds (runtime q.origin)) := by
  obtain ⟨hs, hi⟩ := (isabelle.runtime_iff b _).mp (ToIsabelle.restrict_expand _)
  exact ⟨hs, isabelle.runtime_goals_at b _ hs hi⟩

end Silmaril.Logic.Lem.Development.Target
