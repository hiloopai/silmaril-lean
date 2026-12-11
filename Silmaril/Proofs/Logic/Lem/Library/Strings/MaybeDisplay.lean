module

public import Silmaril.Logic.Lem.Library.Strings.MaybeDisplay.Defs
import all Silmaril.Logic.Lem.Library.Strings.MaybeDisplay.Defs
import all Silmaril.Logic.Lem.Library.Strings.Source.Defs

/-! # Read the two Maybe rows and the argument of the linked Show instance -/

namespace Silmaril.Logic.Lem.Library.Strings.MaybeDisplay.Proofs
open Core Shallow
open Structural.Maybe.Source.Selector (witness)
set_option maxRecDepth 60000
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
attribute [local irreducible] linked display client Source.append
variable (δ : TyEnv 1) (g : (δ 0).carrier → Bytes)
private theorem read : (display t on).apply δ g =
    Structural.Maybe.Source.rows witness (k := 0) δ nothingText
      (fun x => justPrefix ++ Source.append t on (g x) [41]) := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem dictionary (b : Bool) :
    (client t on).apply δ (g, b) = (display t on).apply δ g := by
  rcases on with rfl | rfl <;> lem_rfl

public theorem display_eq (x : Option (δ 0).carrier) :
    (display t on).apply δ g (pack δ x) = format g x := by
  rw [read]
  unfold pack
  erw [Structural.Maybe.Source.rows_rep]
  cases x <;> simp [format, Source.append_eq, List.append_assoc] <;> rfl

public theorem client_eq : (client t on).apply δ = formatted δ := by
  funext d y
  obtain ⟨g, b⟩ := d
  obtain ⟨x, rfl⟩ := (pack δ).surjective y
  erw [dictionary, display_eq, formatted, Equiv.symm_apply_apply]
  rfl

local instance : TypeModel := D

public theorem observe_iff (test : Term (world t on).frag Fin.elim0 (.arr clientScheme.body .bool)) :
    letI := D
    (observe t on test).holds (model t on) ↔
      ∀ (δ : TyEnv 1) (ρ : @Env _ _ D δ Fin.elim0),
        test.eval (model t on).terms δ ρ (formatted δ) = true := by
  refine forall_congr' fun δ => forall_congr' fun ρ => ?_
  have h : (render t on).eval (model t on).terms δ ρ = (client t on).apply δ :=
    eq_of_heq (Ref.eval_term _ _ _ _ _)
  exact (congrArg (fun f => test.eval (model t on).terms δ ρ f = true) (h.trans (client_eq t on δ))).to_iff

end Silmaril.Logic.Lem.Library.Strings.MaybeDisplay.Proofs
