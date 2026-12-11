module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Thms
import Silmaril.Logic.Lem.Recursion.Targets.Thms
import Silmaril.Logic.Lem.Core.Library.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Proofs
open Core Elaboration Indreln.Binders
open Recursion.Clauses.Written (Meanings Assumptions)
variable {t : Surface.Target} {w v : World} {s : Scope} {b : Source.Binding} {e : Extension w v}
  (g : Reading t e s b) {I : TypeModel} (N : @Model I v.frag)

variable {m : Meanings g.lex s [] I}
    (h : Views g.origin.plan (N.reduct e.hom)) (ok : Assumptions g.lex s [] (N.reduct e.hom) m)

include ok h
theorem targets_iff :
    ClosedTargets g.sides N ↔ ∀ δ, ∃ miss, g.Equation δ miss (N.reduct e.hom) m (N _ g.exported.symbol δ) := by
  let f := g.exported.symbol
  have hl : N.reduct (w.lists.comp e.hom) = Lists.model := ok.2.1
  have read (δ : TyEnv 0) (ρ : Env δ (stepCtx g.origin.a)) :
      (global g.exported.symbol).eval N δ ρ = N _ g.exported.symbol δ := eq_of_heq (Ref.eval_term _ _ N δ ρ)
  have law (δ : TyEnv 0) : (g.sides ()).1.value N δ = (g.sides ()).2.value N δ ↔
      h.plan.Equations δ (N _ f δ) := by
    simp only [Reading.sides, Term.value, Term.eval, Ordered.weaken_eval, Term.eval_map, hl, Lists.eval_cons, read]
    erw [Term.eval_map e.hom N δ g.origin.plan.step]
    change (fun x xs => N _ f δ (x :: xs)) =
      (fun x xs => h.plan.step.value (N.reduct e.hom) δ x (N _ f δ xs)) ↔ _
    exact h.plan.cons_iff δ (N _ f δ)
  rw [closedTargets_iff]
  exact ⟨fun hh δ => (g.partial_iff δ h ok _).mp ((law δ).mp (hh () δ)),
    fun hh _ δ => (law δ).mpr ((g.partial_iff δ h ok _).mpr (hh δ))⟩

end Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Proofs
