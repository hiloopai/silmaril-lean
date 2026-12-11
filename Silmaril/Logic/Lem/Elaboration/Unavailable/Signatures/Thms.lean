module

public import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Elaboration.Unavailable.Signatures

/-! # What a checked signature block contributes to the linked world -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures

theorem eligible_iff (path : Key) (s : Scope) (x : String) : eligible path s x ↔ Origin path s x :=
  Proofs.eligible_iff path s x

/-- No body or backend directive, even on a different selection. -/
theorem Origin.noProducer {path s x} (h : Origin path s x) {d} (mem : d ∈ s.block) :
    (∀ v, d.val ≠ .value v) ∧ (∀ p, d.val ≠ .directive p) := by
  have form := h.block d mem
  cases d; cases form <;> simp

/-- Invert a checked job even under combined policies. The actual
lexical block has no implementation and its fresh key has neither
an ordinary nor a numeric interpretation anywhere in the chain. -/
theorem absent {t reg w inputs path x sig} (b : Build t reg w inputs)
    (found : b.files.jobs.any (issued path x sig)) (checked : b.separated) :
    Absent b path x sig :=
  Proofs.absent b found checked

end Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures
