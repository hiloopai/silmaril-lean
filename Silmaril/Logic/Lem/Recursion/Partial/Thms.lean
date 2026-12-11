module

public import Silmaril.Logic.Lem.Recursion.Partial.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Partial

/-! # Equations, finite evaluation and safe completion of a recursive group -/

public section

namespace Silmaril.Logic.Lem.Recursion.Group

open Core Semantics.Domain
open Parameterized (results)

variable {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
  (g : Group F S) (M : Model F) (δ : TyEnv n)

theorem unfold_denote : g.step M (g.denote M δ) = g.denote M δ :=
  fix_eq (g.bodyMap M δ)

theorem denote_le {f : Table S δ Part} (h : g.step M f ≤ f) : g.denote M δ ≤ f :=
  fix_le (f := g.bodyMap M δ) h

/-- The graph is the union of the graphs computed at finite call depths. -/
theorem results_denote :
    results (g.denote M δ) = ⨆ depth, results (fun x => Part.ofOption (g.eval M δ depth x)) :=
  Proofs.results_denote g M

theorem mem_denote_iff (x : Key S δ) (v : Result x) :
    v ∈ g.denote M δ x ↔ ∃ depth, g.eval M δ depth x = some v := by
  rw [← Parameterized.mem_results, results_denote, iSup_apply]
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, Parameterized.mem_results,
    Part.mem_ofOption, Option.mem_def]

theorem total_iff : g.Total M δ ↔ ∀ x, ∃ v depth, g.eval M δ depth x = some v := by
  simp only [Total, Part.dom_iff_mem, mem_denote_iff]

/-- A decreasing natural rank bounds the call stack even with multiple calls. -/
theorem eval_isSome {μ : Key S δ → Nat} (h : g.Decreases M (fun x y => μ x < μ y))
    (depth : Nat) (x : Key S δ) (hx : μ x < depth) : (g.eval M δ depth x).isSome :=
  Proofs.eval_isSome g M h depth x hx

theorem total_of_decreases {r : Key S δ → Key S δ → Prop}
    (wf : WellFounded r) (h : g.Decreases M r) : g.Total M δ :=
  Proofs.total_of_decreases g M wf h

theorem completes_complete (fallback : Table S δ Id) :
    g.Completes M δ (g.complete M δ fallback) := by
  intro x v hv
  classical
  exact (Part.getOrElse_of_dom _ hv.1 _).trans (Part.get_eq_of_mem hv _)

variable {g M δ} {f : Table S δ Id}

theorem Solves.completes (h : g.Solves M f) : g.Completes M δ f :=
  Proofs.solves_completes g M h

/-- On the termination domain the equation holds for every completion. -/
theorem Completes.guarded (h : g.Completes M δ f) (x : Key S δ)
    (hx : (g.denote M δ x).Dom) : g.step M f x = f x :=
  Proofs.guarded g M h x hx

theorem Total.completes (h : g.Total M δ) : g.Completes M δ (g.solution M δ h) :=
  fun _ _ hv => Part.get_eq_of_mem hv _

theorem Total.solves (h : g.Total M δ) : g.Solves M (g.solution M δ h) :=
  funext fun x => h.completes.guarded x (h x)

/-- An independent shallow implementation is equal to the constructed one
if and only if it satisfies one simultaneous unfolding. -/
theorem Total.solves_iff (h : g.Total M δ) : g.Solves M f ↔ f = g.solution M δ h :=
  ⟨fun hf => funext fun x => hf.completes x _ (Part.get_mem (h x)), fun e => e ▸ h.solves⟩

end Silmaril.Logic.Lem.Recursion.Group
