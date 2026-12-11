module

public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Defs
public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Schedule.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Examples.Arithmetic.Source

/-! # Two successive predicate installations from source -/

public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Chain

open Core Source
open Elaboration (World Scope Publication)
variable {D : TypeModel} {Q : Adapter.Full D} {t : Surface.Target} {w : World}
  {s u : Scope} {d e : Surface.Decl} {p q : Publication} (c : Chain Q t w s d p u e q)

/-- At the designated carriers both predicates have exactly the
successive least meanings using the actual earlier constructors. -/
theorem runtime :
    letI := w.types
    c.world.runtime.reduct c.second.hom =
      Compile.extend mul (Compile.extend add (w.runtime.reduct c.constructors)) :=
  Proofs.runtime c

theorem holds (φ : Sentence (withAdd.sum (declarations ternary))) :
    letI := w.types
    (φ.map c.second.hom).holds ⟨w.types, c.world.runtime⟩ ↔
      φ.holds ⟨w.types, Compile.extend mul (Compile.extend add (w.runtime.reduct c.constructors))⟩ := by
  erw [Sentence.holds_map, Interpretation.reduct, c.runtime]

theorem lookup_add : c.world.lookup ["Indreln2", "add"] = some ⟨_, c.addSymbol⟩ := by
  have h := c.second.lookup_old Q c.plainMul (c.first.lookup Q c.plainAdd 0)
  rw [Scope.key, c.paths.1] at h; exact h

theorem lookup_mul : c.world.lookup ["Indreln2", "mul"] = some ⟨_, c.mulSymbol⟩ := by
  have h := c.second.lookup Q c.plainMul 0
  rw [Scope.key, c.paths.2] at h; exact h

theorem add_result (a b : Nat) (z : Peano.Carrier w.types) :
    c.value c.addSymbol (c.numeral a) (c.numeral b) z = true ↔ c.numeral (a+b) = z :=
  Proofs.add_result c a b z

theorem mul_result (a b : Nat) (z : Peano.Carrier w.types) :
    c.value c.mulSymbol (c.numeral a) (c.numeral b) z = true ↔ c.numeral (a*b) = z :=
  Proofs.mul_result c a b z

theorem add_outputs (a b : Nat) (z : Peano.Carrier w.types) :
    z ∈ (Scheduled.addRows a b).map c.numeral ↔
      c.value c.addSymbol (c.numeral a) (c.numeral b) z = true := by
  rw [Scheduled.addRows_eq, List.map_singleton, List.mem_singleton, c.add_result, eq_comm]

theorem mul_outputs (a b : Nat) (z : Peano.Carrier w.types) :
    z ∈ (Scheduled.mulRows a b).map c.numeral ↔
      c.value c.mulSymbol (c.numeral a) (c.numeral b) z = true := by
  rw [Scheduled.mulRows_eq, List.map_singleton, List.mem_singleton, c.mul_result, eq_comm]

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Chain
