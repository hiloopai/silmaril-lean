module

public import Silmaril.SSA.SeparationComparison.Named.Defs
import Silmaril.Proofs.SSA.SeparationComparison.Orbit

/-! Named sequence tests for Neel Krishnaswami's *ssa-v2*, parallel §7.3
and concurrent proofs (A3). See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison
open Nom SepAlg Machine

variable {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {X : Type} [Nominal A X] {M : Machine A S W} {E F : Env A W}
  {D B N : Finset A} {c d : Tree S.R X} {h k : W} {q r : E.Q}

section
variable [MulAction (FinPerm A) E.Q]

omit [Infinite A] in
/-- Each edge orbit respects the original knowledge bound. -/
theorem orbit_named (p : Branch E) (n : E.Named D) : (p.orbit D).Named D :=
  Proofs.orbit_named p n

/-- Test one path at a time with each edge closed under renaming. -/
theorem includes_of_orbits (n : E.Named D)
    (test : ∀ p : Branch E, p.state 0 = q → Includes M (p.orbit D) D c d h (0, q)) :
    Includes M E D c d h q :=
  Proofs.includes_of_orbits n test

end

/-- Tests on the orbits of branches are complete for named refinement. -/
theorem refNom_iff_orbits {s : Finset A} :
    M.RefNom s c d h ↔
      ∀ (E : Env A W) [MulAction (FinPerm A) E.Q] (p : Branch E) (D : Finset A),
        s ⊆ D → E.Named D → Supports (↑D : Set A) (p.state 0) → E.Fits h (p.state 0) →
        Includes M (p.orbit D) D c d h (0, p.state 0) :=
  Proofs.refNom_iff_orbits

/-- Named agreement has an exact path criterion with the same known names. -/
theorem agreeNom_iff_orbits {s : Finset A} :
    M.AgreeNom s c d h ↔
      ∀ (E : Env A W) [MulAction (FinPerm A) E.Q] (p : Branch E) (D : Finset A),
        s ⊆ D → E.Named D → Supports (↑D : Set A) (p.state 0) → E.Fits h (p.state 0) →
        Includes M (p.orbit D) D c d h (0, p.state 0) ∧
          Includes M (p.orbit D) D d c h (0, p.state 0) :=
  Proofs.agreeNom_iff_orbits

/-- A rigid named sequence cannot introduce a fresh name from a supported state. -/
theorem named_line_no_fresh {f : ℕ → W} {e : ℕ → Option (Finset A × Bool)}
    [MulAction (FinPerm A) (line f e).Q] {i j : (line f e).Q} {b : Bool}
    (n : (line f e).Named D) (k : Supports (↑D : Set A) i)
    (m : (line f e).move i N b j) (fresh : Disjoint N D) : N = ∅ :=
  Proofs.named_line_no_fresh n k m fresh

end SSA.SeparationComparison
