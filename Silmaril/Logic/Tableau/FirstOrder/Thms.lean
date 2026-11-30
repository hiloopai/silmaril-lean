module

public import Silmaril.Logic.Tableau.FirstOrder.Defs
import Silmaril.Proofs.Logic.Tableau.FirstOrder.Soundness

@[expose] public section

namespace Silmaril.Logic.Tableau.FirstOrder

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.FirstOrder.Variables

variable {S : FOL.Signature} (M : FOL.Structure S)

/-- Evaluating a substituted formula evaluates each supplied term in the outer assignment. -/
theorem holds_substitute {k l : Nat} {Γ : Fin k → S.S} {Δ : Fin l → S.S}
    (p : FOL.Formula S Γ) (σ : Substitution Γ Δ) (a : ∀ i, M.carrier (Δ i)) :
    (substitute σ p).Holds M a ↔ p.Holds M (fun i => (σ i).eval M.toAlgebra a) :=
  Proofs.Logic.Tableau.FirstOrder.holds_substitute M p σ a

/-- A gamma term supplies exactly the value of the bound variable at its declared sort. -/
theorem holds_instantiate {k : Nat} {Γ : Fin k → S.S} {Ξ : Fin (k + 1) → S.S}
    (tail : Ξ ∘ Fin.succ = Γ) (body : FOL.Formula S Ξ) (t : EQ.Term S.toSignature Γ (Ξ 0))
    (a : ∀ i, M.carrier (Γ i)) :
    (instantiate tail body t).Holds M a ↔
      body.Holds M (extendAssignment M tail (t.eval M.toAlgebra a) a) :=
  Proofs.Logic.Tableau.FirstOrder.holds_instantiate M tail body t a

/-- Every old assertion keeps its truth value when the fresh coordinate receives any value. -/
theorem Branch.weaken_holds {k : Nat} {Γ : Fin k → S.S} {Ξ : Fin (k + 1) → S.S}
    (b : Branch Γ) (tail : Ξ ∘ Fin.succ = Γ) (a : ∀ i, M.carrier (Γ i))
    (x : M.carrier (Ξ 0)) :
    (b.weaken tail).Holds M (extendAssignment M tail x a) ↔ b.Holds M a :=
  Proofs.Logic.Tableau.FirstOrder.weaken_holds M b tail a x

/-- Gamma keeps the assignment. Delta extends it with a witness at the fresh coordinate.
In both cases any satisfying parent gives a satisfying child in the same structure. -/
theorem Expansion.sound {k l : Nat} {Γ : Fin k → S.S} {Δ : Fin l → S.S}
    {b : Branch Γ} {child : Branch Δ} (step : Expansion b child)
    (a : ∀ i, M.carrier (Γ i)) (h : b.Holds M a) :
    ∃ a' : (i : Fin l) → M.carrier (Δ i), child.Holds M a' :=
  Proofs.Logic.Tableau.FirstOrder.expansion_sound M step a h

/-- Refutations compose backwards across local expansions. -/
theorem Expansion.refute {k l : Nat} {Γ : Fin k → S.S} {Δ : Fin l → S.S}
    {b : Branch Γ} {child : Branch Δ} (step : Expansion b child)
    (closed : child.Unsatisfiable) : b.Unsatisfiable :=
  fun N a h => let ⟨a', h'⟩ := step.sound N a h; closed N a' h'

/-- A pair of opposite signs for the same formula closes a branch. -/
theorem Branch.clash {k : Nat} {Γ : Fin k → S.S} {b : Branch Γ} {p : FOL.Formula S Γ}
    (pos : ⟨p, true⟩ ∈ b) (neg : ⟨p, false⟩ ∈ b) : b.Unsatisfiable :=
  fun _ _ h => h _ neg (h _ pos)

/-- Refuting the signed branch of closed formulas gives entailment in the FOL institution. -/
theorem Branch.unsatisfiable_ofEntailment_iff {Γ : Fin 0 → S.S}
    (premises : List (FOL.Formula S Γ)) (conclusion : FOL.Formula S Γ) :
    (ofEntailment premises conclusion).Unsatisfiable ↔
      (FOL.room S).Entails {p | p ∈ premises.map (FOL.Sentence.mk Γ)} ⟨Γ, conclusion⟩ :=
  Proofs.Logic.Tableau.FirstOrder.entails_iff premises conclusion

end Silmaril.Logic.Tableau.FirstOrder
