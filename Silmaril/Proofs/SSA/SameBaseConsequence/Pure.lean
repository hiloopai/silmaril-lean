module

public import Silmaril.SSA.SameBaseConsequence.Comparison
public import Silmaril.SSA.SameBaseConsequence.ReducedPower

/-!
# Changing the background of a pure interpretation

The heterogeneous congruence induction adapts Neel Krishnaswami's
`lean/SSA/Model/Transport.lean` and the Silmaril proof of
`KleisliImage.point_evalP`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.Proofs.SSA.SameBaseConsequence

open CategoryTheory MonoidalCategory _root_.SSA Silmaril.SSA.CalculusInstitution
open Freyd.KleisliImage Silmaril.SSA.SameBaseConsequence

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S T : Sig} (I : Categorical V S) (K : IndexedElgotFreyd.{v} V) (f : SigMap T S)
  {Γ : Ctx T} {A : T.Ty} {ε : Eff}

private theorem same_ctx : ∀ Δ, ((loopModel I K).restrict f).interp.ctx Δ = (I.restrict f).interp.ctx Δ
  | [] => rfl
  | B :: Δ => congrArg (fun X => X ⊗ (I.restrict f).interp.ty B) (same_ctx Δ)

private theorem same_var (x : Var Γ A) :
    HEq (((loopModel I K).restrict f).interp.var x) ((I.restrict f).interp.var x) := by
  induction x with
  | z => exact HEqC.snd (same_ctx I K f _) rfl
  | s _ ih =>
    exact HEqC.comp (HEqC.tensor_eq (same_ctx I K f _) rfl) (same_ctx I K f _) rfl
      (HEqC.fst (same_ctx I K f _) rfl) ih

private theorem same_eval (t : Tm T ε Γ A) :
    ∀ h : ε = Eff.pure,
      HEq (((loopModel I K).restrict f).interp.interpP (h ▸ t)) ((I.restrict f).interp.interpP (h ▸ t)) := by
  induction t <;> intro h <;> cases h <;> simp only [Interp.interpP]
  all_goals
    repeat' first
    | exact same_ctx I K f _
    | exact same_var I K f _
    | rfl
    | apply HEqC.tensor_eq
    | apply HEqC.comp
    | apply HEqC.lift
    | apply HEqC.id
    | apply HEqC.toUnit
    | apply HEqC.fst
    | apply HEqC.snd
    | apply HEqC.case
    | apply HEqC.abort
  all_goals aesop

theorem pure_sat_loopModel (p : Sentence (direct .pure) S) :
    ((Freyd.pure.categoricalIsos V).room S).Sat (loopModel I K) p ↔
      ((Freyd.pure.categoricalIsos V).room S).Sat I p :=
  eq_iff_of_heq (same_eval I K p.link p.equation.lhs rfl) (same_eval I K p.link p.equation.rhs rfl)

theorem pure_theory (I : Categorical V S) :
    ∃ M : Monadic V S, ∀ p : Sentence (direct .pure) S,
      ((Freyd.pure.monadicIsos V).room S).Sat M p ↔ ((Freyd.pure.categoricalIsos V).room S).Sat I p := by
  let E := reducedPower (⊥ : Filter Unit) I.bg
  have thin : Thin E := fun _ _ => ⟨fun a b => Filter.Germ.inductionOn₂ a b fun _ _ =>
    Filter.Germ.coe_eq.mpr Filter.eventually_bot⟩
  let J := loopModel I E
  let r := thinRepresentation E thin
  exact ⟨realize J r, fun p => (sat_realize (pure_invariant V) J r p).trans (pure_sat_loopModel I E p)⟩

end Silmaril.Proofs.SSA.SameBaseConsequence
