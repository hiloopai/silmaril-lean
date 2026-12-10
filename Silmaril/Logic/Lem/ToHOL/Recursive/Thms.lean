module

public import Silmaril.Logic.Lem.ToHOL.Recursive.Defs
import Silmaril.Proofs.Logic.Lem.ToHOL.Recursive

/-! # Validity and conservative extension for recursive HOL equations -/

public section

namespace Silmaril.Logic.Lem.ToHOL.Recursive

open Core Recursion

variable {n k : Nat} {F : Fragment} {S : Signature n k} (g : Group F S)

/-- With the generated primitives fixed, the compiled equations characterize
validity of the group. Existence and termination are separate questions. -/
theorem equations_iff {I : TypeModel} (N : Model (F.sum S.fragment)) :
    (∀ e ∈ equations g, family.holds ⟨I, N.sum builtinModel⟩ e) ↔ g.Valid N :=
  Proofs.equations_iff g N

/-- Solvability in expansions of the old models suffices for reflection.
In particular, this criterion requires neither uniqueness nor termination. -/
theorem entails_iff_of_expansion (ps : Set (Sentence F)) (q : Sentence F)
    (expand : ∀ M : Interpretation F, (∀ p ∈ ps, p.holds M) →
      ∃ E : Interpretation (F.sum S.fragment), E.reduct Hom.left = M ∧ g.Valid E.terms) :
    (Core.plain.room F).Entails ps q ↔
      (family.plain.room (target F S)).Entails (equations g ∪ old S '' ps) (old S q) :=
  Proofs.entails_iff_of_expansion g ps q expand

/-- Totality in every source model of the premises supplies the witnesses
for reflection. Other target models may interpret the primitives freely. -/
theorem entails_iff (ps : Set (Sentence F)) (q : Sentence F)
    (total : ∀ M : Interpretation F, (∀ p ∈ ps, p.holds M) → ∀ δ, g.Total M.terms δ) :
    (Core.plain.room F).Entails ps q ↔
      (family.plain.room (target F S)).Entails (equations g ∪ old S '' ps) (old S q) :=
  entails_iff_of_expansion g ps q fun M hp =>
    letI := M.types
    ⟨⟨M.types, g.extend M.terms (total M hp)⟩, rfl, g.extend_valid M.terms (total M hp)⟩

end Silmaril.Logic.Lem.ToHOL.Recursive
