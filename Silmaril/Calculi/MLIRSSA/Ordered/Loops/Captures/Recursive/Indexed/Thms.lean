module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Comparison
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Renaming
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Syntax
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Renaming

/-! # Compatibility with MLIR signature maps, sentence translation and reducts -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

open Silmaril.MLIR CategoryTheory
open Traces (target treeObserves)

variable {O U V : Pure.OpSignature} (f : OpMap O U) (g : OpMap U V) {Γ R : Ctx} {k : Kind}

theorem Block.map_id (c : Block O Γ k) : c.map (fun o => o) = c := by
  induction c <;> simp only [Block.map, *]

theorem Block.map_comp (c : Block O Γ k) : c.map (fun o => g (f o)) = (c.map f).map g := by
  induction c <;> simp only [Block.map, *]

namespace Indexed

theorem rename_id : rename (O := O) (fun o => o) = 𝟙 (signature O) :=
  Proofs.rename_id

theorem rename_comp : rename (O := O) (U := V) (fun o => g (f o)) = rename f ≫ rename g :=
  Proofs.rename_comp f g

theorem quote_map (c : Block O Γ k) : (quote c).map (rename f) = quote (c.map f) :=
  Proofs.quote_map f c

theorem decode_map (t : Body O (Γ, k)) : decode (t.map (rename f)) = (decode t).map f := by
  obtain ⟨c, rfl⟩ := bodies.surjective t
  change decode ((quote c).map (rename f)) = (decode (quote c)).map f
  erw [quote_map, decode_quote, decode_quote]

variable (c d : Block O Γ (.yield R))

/-- Test any two observation terms at the generated packet interface. -/
@[expose] def test (u v : Observed O Γ R) : Institution.Equation (signature O) :=
  ⟨1, 1, single (.input Γ), single (.observations R), fun _ => u, fun _ => v⟩

theorem test_eq (u v : Observed O Γ R) : test u v = equation (decodeObserved u) (decodeObserved v) := by
  unfold equation
  rw [observe_decode, observe_decode]
  rfl

theorem raw_iff (M : Model (Instr O)) (u v : Observed O Γ R) :
    (test u v).Holds (model M) ↔
      ∀ x s o, treeObserves (behavior M (decodeObserved u) x s) o ↔
        treeObserves (behavior M (decodeObserved v) x s) o := by
  rw [test_eq, satisfaction, candidate_iff]
  simp only [lower_tree]

/-- An equational certificate is sufficient even for infinite or
blocked traces, in every concrete ordered model. -/
theorem holds_of_eqv (M : Model (Instr O)) (h : SSA.Eqv (lower c) (lower d)) :
    (equation c d).Holds (model M) := by
  rw [satisfaction, candidate_iff]
  intro x s o
  rw [validate_candidate M d x s h]

theorem equation_map : (equation c d).map (rename f) = equation (c.map f) (d.map f) :=
  Proofs.equation_map f c d

/-- Use the actual MLIR reduct on any target model. Scalar symbol
maps may identify operations. -/
theorem reduct_iff (N : Institution.Model (signature U)) :
    (equation (c.map f) (d.map f)).Holds N ↔ (equation c d).Holds (N.reduct (rename f)) := by
  rw [← equation_map, Institution.satisfaction]

/-- For the trace model both sides observe the target opcode alphabet. -/
theorem renamed_iff (M : Model (Instr U)) :
    (equation c d).Holds ((model M).reduct (rename f)) ↔
      ∀ e s o, treeObserves (target M (lower (c.map f)) e s) o ↔
        treeObserves (target M (lower (d.map f)) e s) o := by
  rw [← reduct_iff, satisfaction]

end Indexed
end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive
