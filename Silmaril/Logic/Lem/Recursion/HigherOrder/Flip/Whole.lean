module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Flip.File
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Written
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Matching both original operands to the issued code -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Flip
open Core Reconstruction
open scoped Shallow
variable (isa : Bool)

def operand : Whole.Installation (Written.Contract (target isa)) (installation isa).extension
    (scope (target isa) false) decl pub :=
  Written.certified (span := decl.span) (ts := .all) (origin (target isa) false) (program (target isa))
    rfl (by cases isa <;> lem_rfl)

theorem aligned : (Written.alignment (target isa)).install (operand isa) :=
  .single (span := decl.span) (ts := .all) (origin (target isa) false) (program (target isa))
    rfl (by cases isa <;> lem_rfl)

theorem ready : Whole.Ready (Written.alignment (target isa)) (eraseCode (code isa)) :=
  Fin.cases ⟨⟨(applyTree (target isa) false).val⟩, congrArg Term.erase (applyTree (target isa) false).property,
      And.intro trivial trivial⟩
    (Fin.cases ⟨operand isa, aligned isa⟩ fun i => i.elim0)

theorem reconstructed : ∃ x : Whole.BatchTree (Written.profile (target isa)) (target isa) decreasing.val
    (eraseBuild (development isa)), x.Matches (Written.alignment (target isa)) :=
  (Whole.batch_ready_iff _).mp ⟨build_typed (development isa), ready isa, trivial⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Flip
