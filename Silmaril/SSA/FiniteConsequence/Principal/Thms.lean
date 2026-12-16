module

public import Silmaril.SSA.FiniteConsequence.Principal.Observation
import Silmaril.Proofs.SSA.FiniteConsequence.Principal.Evaluation
import Silmaril.Proofs.SSA.FiniteConsequence.Principal.Reflection

/-!
# Monadic countermodels for unconditional inequalities in the ideal model

The construction retains the signature, sorts and pure primitives of the
given countermodel. It need not retain premises. See
`docs/ssa/guides/ssa-principal-consequence.md`.
-/

public section

namespace Silmaril.SSA.FiniteConsequence.Principal

open Filter _root_.SSA Silmaril.SSA.CalculusInstitution Freyd.KleisliImage

universe u
variable {S : Sig} (I : Interp S ideals.{u}) {Γ : Ctx S} {A : S.Ty} {ε : Eff}

/-- After aligning contexts, return relations agree for every bound.
Each test of smallness agrees for all sufficiently large bounds. -/
theorem evaluate (t : Tm S ε Γ A) :
    Approximates atTop (I.interp t) (fun s : Bounds I => (approx I s).interp t) :=
  Silmaril.Proofs.SSA.FiniteConsequence.Principal.evaluate I t

theorem distinguish (a b : Tm S ε Γ A) (h : I.interp a ≠ I.interp b) :
    ∀ᶠ s : Bounds I in atTop, (approx I s).interp a ≠ (approx I s).interp b :=
  Silmaril.Proofs.SSA.FiniteConsequence.Principal.distinguish I a b h

/-- Arbitrary linked equations, including links identifying instructions. -/
theorem eventually_refutes (p : Sentence (direct ε) S)
    (h : ¬ (((Freyd.iter ε).categoricalIsos (Type u)).room S).Sat ⟨ideals, I⟩ p) :
    ∀ᶠ s : Bounds I in atTop,
      ¬ (((Freyd.iter ε).monadicIsos (Type u)).room S).Sat (realizeAt I s) p :=
  Silmaril.Proofs.SSA.FiniteConsequence.Principal.eventually_refutes I p h

/-- The background of the one-premise counterexample cannot distinguish
any monadically valid equation without side conditions. -/
theorem valid (p : Sentence (direct ε) S)
    (h : (((Freyd.iter ε).monadicIsos (Type u)).room S).Entails ∅ p) :
    (((Freyd.iter ε).categoricalIsos (Type u)).room S).Sat ⟨ideals, I⟩ p := by
  by_contra hn
  obtain ⟨s, hs⟩ := (eventually_refutes I p hn).exists
  exact hs (h (realizeAt I s) (fun _ e => e.elim))

/-- Krishnaswami's D translation reflects satisfaction in each model. -/
theorem sat_direct (M : Categorical (Type u) S) (p : Sentence labels S) :
    (((Freyd.iter .imp).categoricalIsos (Type u)).room S).Sat M (p.translate toDirect) ↔
      ((Freyd.lab.categoricalIsos (Type u)).room S).Sat M p :=
  Freyd.holds_D (Freyd.world id) _ ⟨⟨M.bg, (M.restrict p.link).interp⟩⟩ p.equation

theorem label_refutes (p : Sentence labels S)
    (h : ¬ ((Freyd.lab.categoricalIsos (Type u)).room S).Sat ⟨ideals, I⟩ p) :
    ∀ᶠ s : Bounds I in atTop, ¬ ((Freyd.lab.monadicIsos (Type u)).room S).Sat (realizeAt I s) p :=
  (eventually_refutes I _ (mt (sat_direct ⟨ideals, I⟩ p).mp h)).mono fun s hs =>
    mt (sat_direct ((embed _ _).obj (realizeAt I s)) p).mpr hs

theorem lexical_refutes (p : Sentence regions S)
    (h : ¬ ((Freyd.lexical.categoricalIsos (Type u)).room S).Sat ⟨ideals, I⟩ p) :
    ∀ᶠ s : Bounds I in atTop,
      ¬ ((Freyd.lexical.monadicIsos (Type u)).room S).Sat (realizeAt I s) p :=
  label_refutes I (p.translate regionToLabel.equation) h

theorem anf_refutes (p : Sentence anf S)
    (h : ¬ ((Freyd.anfRegion.categoricalIsos (Type u)).room S).Sat ⟨ideals, I⟩ p) :
    ∀ᶠ s : Bounds I in atTop,
      ¬ ((Freyd.anfRegion.monadicIsos (Type u)).room S).Sat (realizeAt I s) p :=
  lexical_refutes I (p.translate anfToRegion.equation) h

theorem strict_refutes (p : Sentence strict S)
    (h : ¬ ((Freyd.strictRegion.categoricalIsos (Type u)).room S).Sat ⟨ideals, I⟩ p) :
    ∀ᶠ s : Bounds I in atTop,
      ¬ ((Freyd.strictRegion.monadicIsos (Type u)).room S).Sat (realizeAt I s) p :=
  lexical_refutes I (p.translate strictToRegion.equation) h

theorem program_refutes (p : Sentence ordinary S)
    (h : ¬ ((Freyd.program.categoricalIsos (Type u)).room S).Sat ⟨ideals, I⟩ p) :
    ∀ᶠ s : Bounds I in atTop,
      ¬ ((Freyd.program.monadicIsos (Type u)).room S).Sat (realizeAt I s) p :=
  lexical_refutes I (p.translate programToRegion.equation) h

end Silmaril.SSA.FiniteConsequence.Principal
