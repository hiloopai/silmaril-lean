module

public import Silmaril.Calculi.ForspControlCategory.Defs
import Silmaril.Proofs.Calculi.ForspControlCategory.Regions

/-! # Exact finite successes of the λSSA compiler -/

public section
namespace Silmaril.Calculi.ForspControlCategory

open ForspControl ForspTyped.Partial
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {xs : Code α Φ} {s : W} {x : Value α} {out : Store α Φ W}

theorem spec_exact : Exact (spec input instr) input instr :=
  ⟨spec_supports, fun h => .inl h⟩

theorem handler_exact (op : Op α Φ W) :
    Exact (Forsp.graph (handler input op)) input (fun f a s b t => op f a s = some (b, t)) :=
  Proofs.handler_exact op

/-- Installing the ordinary library cannot introduce new successful outputs. -/
theorem prelude_iff (H : Exact rel input instr) (a : Code α Φ) :
    denote rules rel (.list (prelude ++ a)) ⟨primitives, xs, s⟩ (.ok out) ↔
      denote rules rel (.list a) ⟨library, xs, s⟩ (.ok out) :=
  Proofs.prelude_iff H a

theorem output_inj {j k : Nat} {v : Value α} {t : W}
    (eq : (⟨library, box (transfer j x) :: xs, s⟩ : Store α Φ W) =
      ⟨library, box (transfer k v) :: xs, t⟩) :
    j = k ∧ x = v ∧ s = t :=
  Proofs.output_inj eq

/-- All successful final stores, including the stack suffix and world. -/
theorem term_iff (H : Exact rel input instr) (a : Tm Φ) :
    denote rules rel (.list (term 0 a)) ⟨library, xs, s⟩ (.ok out) ↔
      ∃ v t, Isotope.LambdaSSA.Semantics.Tm.Eval instr input a s v t ∧
        out = ⟨library, box v :: xs, t⟩ :=
  Proofs.term_iff H a

/-- Nested and mutually recursive CFGs need no termination or typing premise. -/
theorem region_iff (H : Exact rel input instr) (r : Region Φ) :
    denote rules rel (.list (region 0 r)) ⟨library, xs, s⟩ (.ok out) ↔
      ∃ k v t, Eval instr input r s k v t ∧ out = ⟨library, box (transfer k v) :: xs, t⟩ :=
  Proofs.region_iff H r

/-- Converse in the original compiler's universally framed interface. -/
theorem returns_region (H : Exact rel input instr) (r : Region Φ) {k : Nat} {v : Value α} {t : W} :
    Returns rel (region 0 r) s (transfer k v) t ↔ Eval instr input r s k v t :=
  Proofs.returns_region H r

theorem runs_region_iff (H : Exact rel input instr) (r : Region Φ) :
    (∃ n, Forsp.Runs rules rel n (.start (.list (region 0 r)) library xs s) (.done out)) ↔
      ∃ k v t, Eval instr input r s k v t ∧ out = ⟨library, box (transfer k v) :: xs, t⟩ :=
  (adequacy (r := .ok out)).symm.trans (region_iff H r)

theorem run_region_iff (op : Op α Φ W) (r : Region Φ) :
    (∃ n, Forsp.run rules (handler input op) n (.start (.list (region 0 r)) library xs s) = .done out) ↔
      ∃ k v t, Eval (fun f a u b w => op f a u = some (b, w)) input r s k v t ∧
        out = ⟨library, box (transfer k v) :: xs, t⟩ :=
  (executable (r := .ok out)).symm.trans (region_iff (handler_exact op) r)

/-- Single-argument entry consumes the argument, replacing it by a tagged exit. -/
theorem entry_iff (H : Exact rel input instr) (r : Region Φ) :
    denote rules rel (.list (entry r)) ⟨library, box x :: xs, s⟩ (.ok out) ↔
      ∃ k v t, Eval instr (extend input x) r s k v t ∧
        out = ⟨library, box (transfer k v) :: xs, t⟩ :=
  Proofs.entry_iff H r

end Silmaril.Calculi.ForspControlCategory
