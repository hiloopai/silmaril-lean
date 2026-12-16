module

public import Silmaril.SSA.NativeEquations.Words.Defs
import Silmaril.Proofs.SSA.NativeEquations.SourceWords
import Silmaril.Proofs.SSA.NativeEquations.NativeWords

/-! # Conservativity for mixed unit calls with a returning or divergent tail -/

public section

namespace SSA.NativeEquations.Words

open Silmaril.Isotope.LetIter.LocallyNameless

attribute [local instance] types effects

variable {P E : Type} {fs gs : List (P ⊕ E)} {s t : Bool} {L : Ctx (sig P E)}

local notation "Γ₀" => (Silmaril.Isotope.Ctx.nil : Silmaril.Isotope.Ctx Empty (Silmaril.Ty Empty))

/-- All symbols declared pure satisfy the native model's purity requirement. -/
theorem respects_purity :
    Silmaril.Isotope.Semantics.InstructionModel.RespectsPure (ε := Bool) (instructions P E) :=
  Proofs.respects

/-- The two interpreters compute the same tree even in unused ambient contexts. -/
theorem same_tree {Γ : Ctx (sig P E)} (γ : (model P E).ctx Γ)
    {n : Nat} {β : Silmaril.Isotope.BoundCtx (Silmaril.Ty Empty) n}
    (ρ : Silmaril.Isotope.Semantics.BoundEnv D β) (fs : List (P ⊕ E)) (s : Bool) :
    (model P E).interp (source fs s) γ =
      (typed β fs s).denote D (instructions P E) (fun x => x.elim) ρ :=
  (Proofs.interp_source fs s γ).trans (Proofs.denote_native fs s ρ).symm

/-- At the empty input, inherited equality sees exactly the ordered requests
and whether the tail spins. The output may be any fixed unit exit. -/
theorem inherited_iff (x : Var L .unit) :
    Rgn.Eqv (send x (source (Γ := []) fs s)) (send x (source gs t)) ↔
      visible fs = visible gs ∧ s = t :=
  (send_iff x).trans Proofs.source_iff

/-- The abort extension cannot identify different observations. -/
theorem repaired_iff :
    AbortEquiv false Γ₀ .nil (native fs s) (native gs t) U ↔ visible fs = visible gs ∧ s = t :=
  ⟨Proofs.necessary, fun h => .equiv (Proofs.sufficient h)⟩

/-- Historical LetIter suffices to derive every equality on these endpoints. -/
theorem exact_iff :
    Equiv false Γ₀ .nil (native fs s) (native gs t) U ↔ visible fs = visible gs ∧ s = t :=
  ⟨fun h => Proofs.necessary (.equiv h), Proofs.sufficient⟩

/-- Both directions allow arbitrary intermediate terms in each theory. -/
theorem inherited_iff_exact (x : Var L .unit) :
    Rgn.Eqv (send x (source (Γ := []) fs s)) (send x (source gs t)) ↔
      Equiv false Γ₀ .nil (native fs s) (native gs t) U :=
  (inherited_iff x).trans exact_iff.symm

theorem inherited_iff_repaired (x : Var L .unit) :
    Rgn.Eqv (send x (source (Γ := []) fs s)) (send x (source gs t)) ↔
      AbortEquiv false Γ₀ .nil (native fs s) (native gs t) U :=
  (inherited_iff x).trans repaired_iff.symm

end SSA.NativeEquations.Words
