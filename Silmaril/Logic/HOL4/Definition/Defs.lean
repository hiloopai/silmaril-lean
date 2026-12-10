module

public import Silmaril.Logic.HOL4.Theory.Thms

@[expose] public section

/-! # Single, nonrecursive polymorphic constant definitions -/

namespace Silmaril.Logic.HOL4

open Institution

variable {O : TypeOps} {S : Signature O}

/-- A closed right-hand side typed in the *old* signature. All its
type variables occur in the result type by `Scheme.covers`. -/
structure Definition (S : Signature O) where
  key : QName
  external : key.external
  fresh : S.lookup key = none
  scheme : Scheme O
  rhs : Term S [] scheme.type

namespace Definition

variable (d : Definition S)

def target : Signature O where
  lookup q := if q = d.key then some d.scheme else S.lookup q
  external q s h := by
    by_cases eq : q = d.key
    · exact eq.symm ▸ d.external
    · exact S.external q s (by simpa [eq] using h)

theorem declared : d.target.lookup d.key = some d.scheme := by simp [target]

theorem inclusion : S ≤ d.target := by
  intro q s h
  have ne : q ≠ d.key := by rintro rfl; simp [d.fresh] at h
  simpa [target, ne] using h

def ref {n : Nat} {Γ : List (Ty O n)} (σ : Fin d.scheme.params → Ty O n) :
    Term d.target Γ (d.scheme.type.subst σ) :=
  .const ⟨d.key, d.scheme, σ⟩ d.declared

def equation (σ : Fin d.scheme.params → Ty O 0) : Sentence d.target :=
  .eq (d.ref σ) ((d.rhs.subst σ).map d.inclusion)

/-- Keep the parent's assertions and add all ground instances of the equation. -/
def presentation (E : Set (Sentence S)) : Presentation (institution O) :=
  ⟨d.target, (Term.map d.inclusion '' E) ∪ Set.range d.equation⟩

/-- The shallow type of an implementation using the parent model. -/
abbrev Native := (M : Model S) → d.scheme.Meaning M.families

/-- Lean implementation as a family of values (functions at arrow types). -/
noncomputable def meaning (M : Model S) : d.scheme.Meaning M.families :=
  fun σ => (d.rhs.subst σ).closed M

/-- Interpret the new symbol by its right-hand side, leaving all others intact. -/
noncomputable def expand (M : Model S) : Model d.target where
  families := M.families
  value q s h :=
    if eq : q = d.key then
      have same : d.scheme = s := Option.some.inj (d.declared.symm.trans (eq ▸ h))
      same ▸ d.meaning M
    else M.value q s (by simpa [target, eq] using h)

end Definition
end Silmaril.Logic.HOL4
