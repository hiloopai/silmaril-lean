module

public import Silmaril.Logic.Lem.Numeric.Class.Whole.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Class.Whole.Installation

/-! # The domain and primitive interpretation of a length-qualified operand -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Whole
open Elaboration (World Scope Frame Extension Publication bindingRhs)
open Source.Whole (Populated Export Trees)
open Reconstruction.Whole (Plan Covered)
variable {t : Surface.Target} {s : Scope} {l : Surface.Span} {ts : Surface.Targets} {b : Surface.Binding Surface.Expr}
    {x : Surface.Name} {rhs : Surface.Expr} {sig : Source.Signature}
    {plan : Plan ⟨l, .value (.plain ts b)⟩} {p : Publication}

variable {w v : World} {f : Extension w v}

/-- Neither component of the union can drop a permitted assignment. -/
theorem contract_domain (a : Standard.Prepared t)
    (h : combined a f s ⟨l, .value (.plain ts b)⟩ p plan)
    (shape : bindingRhs b = some (x, rhs)) (pending : s.pendingFamilies.lookup x.val = some sig) :
    Populated sig ∧ (plan (0 : Fin 1)).Index = {ν // Satisfies sig.scheme.ranges ν} := by
  rcases h with h | ⟨_, h⟩
  · exact Source.Whole.contract_domain h shape pending
  · exact Proofs.domain h shape pending

theorem impossible (a : Standard.Prepared t) (shape : bindingRhs b = some (x, rhs))
    (pending : s.pendingFamilies.lookup x.val = some sig) (empty : ¬ Populated sig) :
    ¬ Covered (combined a) f s ⟨l, .value (.plain ts b)⟩ p := by
  rintro ⟨_, h, _⟩; exact empty (contract_domain a h shape pending).1

variable {T : Core.TypeModel} {q : Qualified} {notes : List Note} {inh : Populated q.plain}
    {raw e : Surface.ExprNode} (hd : w.types = Vector.types T) (u : Inside s q raw e)
    (ys : Trees w.frame s.visible raw (family w notes inh u)) (M : @Core.Model w.types w.frag)

/-- For arbitrary preceding symbols at the fixed carriers, the source
equation determines exactly one interpretation of the entire family. -/
theorem unique_assignment :
    ∃! z : @Core.Model (Vector.types T) q.lower.scheme.fragment,
      q.lower.scheme.valuesEquiv _ z = value hd u ys M :=
  (q.lower.scheme.valuesEquiv _).bijective.existsUnique _

theorem computes_iff {k} (out : Export T v.frame k q.lower) (N : @Core.Model v.types v.frag) :
    out.value N = value hd u ys M ↔
      @Core.Model.reduct (Vector.types T) _ _ out.hom (out.types ▸ N) =
        (q.lower.scheme.valuesEquiv _).symm (value hd u ys M) :=
  (q.lower.scheme.valuesEquiv _).eq_symm_apply.symm

end Silmaril.Logic.Lem.Numeric.Class.Whole
