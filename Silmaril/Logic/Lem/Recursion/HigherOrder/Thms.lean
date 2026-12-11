module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Defs
public import Silmaril.Logic.Lem.Recursion.WellFounded.Thms
public import Silmaril.Logic.Lem.Recursion.Targets.Thms
public import Silmaril.Logic.Lem.Recursion.Targets.Native.Thms
public import Silmaril.Logic.Lem.Development.Primitives.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Solution

/-! # Unfolding and uniqueness from well-founded dependence -/

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder
open Core

section
universe u v
variable {A : Type u} {B : A → Type v}
  {Φ : ((x : A) → B x) → (x : A) → B x} {r : A → A → Prop}

/-- Uniqueness itself needs neither a decision procedure nor padding. -/
theorem Local.unique (h : Local Φ r) (wf : WellFounded r) {f g} (hf : f = Φ f) (hg : g = Φ g) : f = g :=
  Proofs.unique wf h hf hg

theorem Local.equation [DecidableRel r] (h : Local Φ r) (wf : WellFounded r) (pad : (x : A) → B x) :
    run Φ r wf pad = Φ (run Φ r wf pad) :=
  Proofs.equation wf h pad
end

variable {D : TypeModel} {F : Fragment} {n k : Nat} {S : Signature n k} {δ : TyEnv n}
  {M : Model F} {r : Key S δ → Key S δ → Prop}

/-- The existing saturated-call criterion implies semantic dependence. -/
theorem group_local (g : Group F S) (less : g.Decreases M r) :
    Local (g.step (m := Id) M) r :=
  Proofs.group_local M g less

theorem run_group [DecidableRel r] (g : Group F S) (wf : WellFounded r)
    (less : g.Decreases M r) (pad : Table S δ Id) :
    run (g.step (m := Id) M) r wf pad = g.evalWF M δ wf less :=
  (group_local g less).unique wf ((group_local g less).equation wf pad) (g.evalWF_solves M δ wf less).symm

variable {a b : Ty n} {u : Body F a b}

theorem Descent.equation (h : Descent u M δ) : h.eval = step u M δ h.eval :=
  letI := h.test
  h.depends.equation h.order.wf _

/-- Also the premise of the independent HOL4 and Isabelle model criteria. -/
theorem Descent.determines (h : Descent u M δ) : Native.Determines (.lam u) M δ h.eval :=
  fun _ => ⟨fun eq => h.depends.unique h.order.wf eq h.equation, fun eq => eq.symm ▸ h.equation⟩

/-- No descent premise is needed to *state* the equation in the targets. -/
theorem targets_iff (u : Body F a b) (N : Model (F.sum (Spine.decl (.arr a b)))) :
    ClosedTargets (sides u) N ↔ solutions u ⟨D, N.reduct Hom.left⟩ (N.reduct Hom.right) :=
  Proofs.targets_iff u N

theorem solutions_iff (h : ∀ η, Descent u M η) (v : Model (Spine.decl (.arr a b))) :
    solutions u ⟨D, M⟩ v ↔ v = table u M h := by
  refine ⟨fun e => ?_, fun eq => eq.symm ▸ fun η => (h η).equation⟩
  funext s c η
  cases c; exact ((h η).determines _).mp (e η)

theorem unique_expansion (C : Development.Contract F) (old : Interpretation F) (ok : old ∈ C.admitted)
    (h : letI := old.types; ∀ η, Descent u old.terms η) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (solutions u))).admitted, N.reduct Hom.left = old :=
  letI := old.types
  Development.primitives_unique C _ old ok
    ⟨table u old.terms h, (solutions_iff h _).mpr rfl, fun v hv => (solutions_iff h v).mp hv⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder
