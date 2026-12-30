module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Thms

/-! Evidence transfer shared by the named `HAVE` and `SUFFICES` examples.
Only the leaf obligations matter, not the proof that produced them. -/

namespace Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples

open Silmaril.Logic.Temporal.TLA.Smt.Integer
open Leaf (Scoped)

/-- Evidence for a leaf is evidence for any leaf with the same obligation: a certificate is
bound to the obligation, not to the leaf's citations. -/
@[expose] public def transfer {a b : Scoped} (same : b.obligation = a.obligation)
    (evidence : Steps.ScopedEvidence a) : Steps.ScopedEvidence b :=
  ⟨⟨evidence.certificate.input, same.trans evidence.certificate.bound⟩, evidence.weights,
    evidence.refutation, evidence.refutes⟩

/-- Evidence for the leaves of `ys` gives evidence for the leaves of `xs`, when both lists have
the same obligations in order. -/
@[expose] public noncomputable def evidenceOf {xs ys : List Scoped}
    (same : xs.map (·.obligation) = ys.map (·.obligation))
    (evidence : ∀ leaf ∈ ys, Steps.ScopedEvidence leaf) :
    ∀ leaf ∈ xs, Steps.ScopedEvidence leaf := by
  induction xs generalizing ys with
  | nil => exact fun _ member => absurd member List.not_mem_nil
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd same (by simp)
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at same
      intro leaf member
      by_cases first : leaf = x
      · subst first
        exact transfer same.1 (evidence y List.mem_cons_self)
      · exact ih same.2 (fun l m => evidence l (List.mem_cons_of_mem _ m)) leaf
          ((List.mem_cons.mp member).resolve_left first)

end Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples
