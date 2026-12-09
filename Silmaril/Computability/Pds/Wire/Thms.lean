module

public import Silmaril.Computability.Pds.Wire.Defs
public import Silmaril.Computability.Pds.Stage.Thms
import Silmaril.Proofs.Computability.Pds.Wire

/-!
# Finite-stack wiring: the transition-preservation theorems

`stepAux_extStmt` is the one-statement fact: running `extStmt q` on the extended stacks is
running `q` on the old ones, with the new stacks left as they were. Everything else follows
from it. `runs_running` and `runs_halted` carry an exact-step run of the original machine to the
extended machine whenever the extended machine agrees with it (`Embeds`) at the labels marked
`P`. The labels not marked are where the extended machine does its own work; the original
machine is only asked to stop there — to halt, for a run that ends at a running label, or to
stay put, for a run that ends halted — which is what makes those labels unreachable before the
end of the run, so the step count carries over unchanged.
-/

public section

namespace Silmaril.Computability.Pds.Wire

open Silmaril.Computability.Pds.Stage
open Turing

variable {K J : Type} [DecidableEq K] [DecidableEq J] {Γ : K → Type} {Δ : J → Type}
variable {Λ σ : Type}

omit [DecidableEq K] [DecidableEq J] in
theorem extStk_inl (S : ∀ k, List (Γ k)) (E : ∀ j, List (Δ j)) (k : K) :
    extStk S E (Sum.inl k) = S k := rfl

omit [DecidableEq K] [DecidableEq J] in
theorem extStk_inr (S : ∀ k, List (Γ k)) (E : ∀ j, List (Δ j)) (j : J) :
    extStk S E (Sum.inr j) = E j := rfl

/-- Writing an old stack of the extended family writes that stack. -/
theorem extStk_update_inl (S : ∀ k, List (Γ k)) (E : ∀ j, List (Δ j)) (k : K)
    (v : List (Γ k)) :
    Function.update (extStk S E) (Sum.inl k) v = extStk (Function.update S k v) E :=
  Proofs.Computability.Pds.Wire.extStk_update_inl S E k v

/-- Writing a new stack leaves the old ones alone. -/
theorem extStk_update_inr (S : ∀ k, List (Γ k)) (E : ∀ j, List (Δ j)) (j : J)
    (v : List (Δ j)) :
    Function.update (extStk S E) (Sum.inr j) v = extStk S (Function.update E j v) :=
  Proofs.Computability.Pds.Wire.extStk_update_inr S E j v

/-- **One statement, transition-preserving**: the embedded statement does on the extended
stacks exactly what the original does, and the new stacks keep their contents. -/
theorem stepAux_extStmt (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (E : ∀ j, List (Δ j)) :
    TM2.stepAux (extStmt Δ q) v (extStk S E) = extCfg E (TM2.stepAux q v S) :=
  Proofs.Computability.Pds.Wire.stepAux_extStmt q v S E

/-- One transition at a label where the extended machine embeds the original. -/
theorem step_extCfg {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ → TM2.Stmt (extAlph Γ Δ) Λ σ}
    {l : Λ} (h : M' l = extStmt Δ (M l)) (v : σ) (S : ∀ k, List (Γ k))
    (E : ∀ j, List (Δ j)) :
    TM2.step M' (extCfg E ⟨some l, v, S⟩) = (TM2.step M ⟨some l, v, S⟩).map (extCfg E) :=
  Proofs.Computability.Pds.Wire.step_extCfg h v S E

/-- **Runs that end running carry over exactly.** If the original machine halts at every label
the extended machine handles itself, a run of it that ends at a running configuration never
passed through such a label, and the extended machine makes the same run in the same number of
transitions, its new stacks untouched. The run may end *at* such a label: that is how control
is handed to the extended machine's own statements. -/
theorem runs_running {P : Λ → Prop} {M : Λ → TM2.Stmt Γ Λ σ}
    {M' : Λ → TM2.Stmt (extAlph Γ Δ) Λ σ} (hE : Embeds P M M')
    (hH : ∀ l, ¬ P l → M l = .halt) (E : ∀ j, List (Δ j)) {k : Nat}
    {c c' : TM2.Cfg Γ Λ σ} (h : RunsTo M k c c') (hc' : c'.l ≠ none) :
    RunsTo M' k (extCfg E c) (extCfg E c') :=
  Proofs.Computability.Pds.Wire.runs_running hE hH E k c c' h hc'

/-- **Runs that halt carry over exactly.** If the original machine stays put at every label the
extended machine handles itself, a halting run of it never reached such a label, and the
extended machine halts in the same configuration after the same number of transitions. -/
theorem runs_halted {P : Λ → Prop} {M : Λ → TM2.Stmt Γ Λ σ}
    {M' : Λ → TM2.Stmt (extAlph Γ Δ) Λ σ} (hE : Embeds P M M')
    (hS : ∀ l, ¬ P l → M l = .goto fun _ => l) (E : ∀ j, List (Δ j)) {k : Nat}
    {c c' : TM2.Cfg Γ Λ σ} (h : RunsTo M k c c') (hc' : c'.l = none) :
    RunsTo M' k (extCfg E c) (extCfg E c') :=
  Proofs.Computability.Pds.Wire.runs_halted hE hS E k c c' h hc'

end Silmaril.Computability.Pds.Wire

end
