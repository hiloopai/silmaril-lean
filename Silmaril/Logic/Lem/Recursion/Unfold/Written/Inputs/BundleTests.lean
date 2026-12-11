module

import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Tests
import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Tests
import all Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples
import all Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Read
import all Silmaril.Logic.Lem.Reconstruction.Whole.Standard
import all Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # A complete Whole check with the actual supplemental components and hooks -/

namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Client
open Indreln.Source.Comparison Reconstruction.Whole
open scoped Shallow
noncomputable section
set_option maxRecDepth 65536

abbrev files := Source.Written.Inputs.Examples.files
abbrev basis (isa : Bool) := (Source.Written.Inputs.Examples.project isa).prepared
def arb : Library.Collections.Ordered.Arbitrary := fun _ _ _ => []
def outside : Library.Lists.Unfoldr.Outside := fun _ _ _ _ => []
def setup : (isa : Bool) → Setup (target isa)
  | false => .overOrdered (basis false) arb (Library.Lists.Unfoldr.adapter .hol (basis false).groups outside) rfl
  | true => .combined (basis true) (Library.Lists.Unfoldr.adapter .isabelle (basis true).groups outside) rfl

theorem governs : (isa : Bool) → Governed (setup isa).rules
  | false => (Governed.ordered (basis false) arb).unfoldr
  | true => (Governed.standard (basis true)).unfoldr

def linked (isa : Bool) := files.link (setup isa).rules (setup isa).prepared.types (setup isa).hooks
  (by cases isa <;> lem_rfl)

/-- Check every job, including both assertions. -/
theorem complete (isa : Bool) :
    let c := setup isa
    let base := Bundle.component c.prepared c.incl 256 c.hooks
    let recs := bundle c.rules c.prepared.types (governs isa)
    let R := (recs.union base).readerWith c.prepared c.incl 256 c.hooks
    (R.readBuild? (linked isa).development rfl rfl).isSome := by cases isa <;> lem_rfl

end

run_elab do
  for ax in ← Lean.collectAxioms ``complete do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "complete depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Client
