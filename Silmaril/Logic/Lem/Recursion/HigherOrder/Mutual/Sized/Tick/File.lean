module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Written
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs

/-! # The original file, the supplied installation and its exact operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick
open scoped Shallow

def installation := (origin false).install cls extra.rules on program (clauses false) (by lem_rfl)

def schedule (loop : Bool) := (jobs loop).dropLast ++ [Elaboration.Job.install (scope loop) (decl loop) header.publication]

theorem issued (loop : Bool) : jobs loop = schedule loop := by cases loop <;> lem_rfl

def code : Elaboration.Code start (schedule false) installation.world :=
  Shallow.Checkpoint.joinCode (prelude false).val.2 (.install installation.checked (by lem_rfl) (.done _))

def typed : Elaboration.TypedFile t [] start (file false) installation.world :=
  ⟨"Mutual", by lem_rfl, rfl, by decide +kernel, (layout false).val.val.1, schedule false,
    (issued false) ▸ (layout false).val.property, code, fun h => (h (by lem_rfl)).elim⟩

def development : Elaboration.DevelopmentWith policy D mutualFiles.val :=
  ⟨_, .refl _, _, _, .cons typed (.nil _ _)⟩

theorem matched :
    ∃ x : Reconstruction.Whole.Installation (Written.contract t) installation.extension (scope false)
      (decl false) header.publication, Written.law t x :=
  Written.issued cls on (origin false) program extra.rules (clauses false) (by lem_rfl)

theorem targets : letI := previous.types
    ClosedTargets ((origin false).sides program.vectors) development.world.runtime :=
  (origin false).installed cls program on

/-- The installed functions satisfy the source equations at every admitted
width, type assignment and pair of dictionaries. -/
theorem original (ys : Forest (origin false) program.types) :
    letI := D
    ∀ v δ, Equations (origin false) program.types ys previous.runtime v δ
      (header.tables (program.types ▸ @Core.Model.reduct previous.types _ _ Core.Hom.right development.world.runtime) v δ) :=
  ((origin false).source_iff program on ys _).mpr rfl

def left := (Shallow.family? development ["Mutual", "leftalias"] (header.spec 0).lower.profile).get (by lem_rfl)

theorem canonical : left.key = ["Mutual", "tickleft"] := by lem_rfl

/-- Via the public alias, the choice of method is observable on
every pair of dictionary arguments, even without installed factories. -/
theorem result_at (v : header.Index) (δ : Core.TyEnv 1) (b : Bool)
    (x : (δ 0).carrier) (xs : Fin (v.val 0) → Bool)
    (f : (δ 0).carrier → Bool) (g : (Fin (v.val 0) → Bool) → Bool) (p q : Bool) :
    left.apply v.val v.property δ (f, p) (g, q) b x xs = if b then f x else g xs := by lem_rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick
