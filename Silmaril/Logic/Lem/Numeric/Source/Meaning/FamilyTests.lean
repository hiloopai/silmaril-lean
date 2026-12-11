module

import Silmaril.Logic.Lem.Numeric.Source.Meaning.Public
import Silmaril.Logic.Lem.Numeric.Source.Meaning.Targets
meta import Silmaril.Logic.Lem.Numeric.Source.Meaning.Public
import all Silmaril.Logic.Lem.Numeric.Shallow.Matrix
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Direct source meanings of actual numeric family installations -/

namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Tests
open scoped Shallow

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

/-- The exact nonlinear RHS retained by the linker, with its intrinsic
tree and whole-function equation on both targets. -/
private def matrix := (publicSource? (Matrix.linked ht) ["Matrix","cell"]).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

example : ∃ s x, Public (Matrix.linked ht) ["Matrix","cell"] s x (matrix ht).val := (matrix ht).property

private def files := lem_files% ["check.lem" => "
class (P 'a) val test : 'a -> bool end
val both : forall 'a ''n ''w. P 'a; ''w = ''n + ''n, ''w >= 1, ''n >= 1 => vector 'a ''w -> vector 'a ''n -> bool
let both v x = if test v.[0] then test x.[0] else false"]

private def checked := files.standard t (by rcases ht with rfl | rfl <;> lem_rfl)
private def both := (publicSource? (checked ht) ["Check","both"]).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

example : ∃ s x, Public (checked ht) ["Check","both"] s x (both ht).val := (both ht).property

private def ranges : List (Constraint 2) :=
  [.eq (.var 1) (.add (.var 0) (.var 0)), .le (.lit 1) (.var 1), .le (.lit 1) (.var 0)]

example : (((checked ht).development.world.familyAt ["Check","both"]).map fun f =>
    if h : f.lengths = 2 then h ▸ f.scheme.ranges else []) = some ranges := by
  rcases ht with rfl | rfl <;> lem_rfl

example (n w : Nat) : Satisfies ranges (fun i => if i.val = 0 then n else w) ↔
    w = n + n ∧ 0 < n := by
  simp [ranges, Satisfies, Constraint.holds, Core.NumExpr.eval]
  omega

run_cmd do
  for n in [``Instances.of_call, ``Instances.licensed, ``Instances.realizes,
      ``Position.repeated, ``admits_iff, ``qualified_admits_iff, ``Methods.value_iff,
      ``plain_targets, ``qualified_targets, ``Reads.lower, ``admitted_iff_source, ``read_plain, ``read_qualified,
      ``plain, ``qualified, ``published, ``matrix, ``both] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Tests
