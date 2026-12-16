module

public import Silmaril.SSA.TypedHoare.Concurrent.Thms

/-! # Weakest assertions for open CSL

Neel Krishnaswami's source assertions must be equivariant. Test all
finite renamings to obtain the largest equivariant part of a predicate.
This works even before proving the machine equivariant.
-/

@[expose] public section

namespace Silmaril.SSA.TypedHoare

open _root_.SSA SSA.Nom SSA.Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} {Γ : Ctx S} {l : S.LTy}

/-- Right adjoint to interpreting a nominal assertion as a family of
sets. This universal quantifier is over renamings. -/
def interior (I : Ref.Model A S W) (U : I.env Γ → Set W) : Assn I Γ where
  sat γ := {w | ∀ π : FinPerm A, π • w ∈ U (π • γ)}
  smul_mem π γ w h ρ := by
    rw [← mul_smul, ← mul_smul]
    exact h (ρ * π)

namespace Open

variable {T : ThrModel I} (r : Concurrent.Region T Γ l) (L : LTyR T.parts Γ l)

/-- Liberal safety of an open thread at every permitted known-name set. -/
noncomputable def wlp : CAssn T Γ :=
  interior T.parts fun γ => {a | ∀ D, supp γ ⊆ D → supp a.1 ⊆ D →
    SafeAt L γ D (r.den γ) a}

/-- The stronger source judgment accounts for every allowed entry level
and obligation set, and constrains the obligation at the exit. -/
noncomputable def wp : CAssn T Γ :=
  interior T.parts fun γ => {a | ∀ D, supp γ ⊆ D → supp a.1 ⊆ D →
    ∀ m O, a.2.Allows m O → SafeAtT L γ D (r.den γ) a m O}

end Open

end Silmaril.SSA.TypedHoare
