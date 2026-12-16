module

public import Silmaril.SSA.HigherEEC.Types
import Silmaril.Proofs.SSA.HigherEEC.Types

/-! # Embedding Krishnaswami's native types, contexts and stoups -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC

open CategoryTheory MonoidalCategory
open _root_.SSA (Sig Model ElgotModel Distributive)
open _root_.SSA.EEC

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] (M : Model V) {B : Type} (b : B → V)

theorem valObj_ofValue (a : VTy B) : valObj M b (ofValue a) = vty M b a :=
  Silmaril.Proofs.SSA.HigherEEC.valObj_ofValue M b a

theorem compObj_ofComputation (p : CTy B) : compObj M b (ofComputation p) = cty M b p :=
  Silmaril.Proofs.SSA.HigherEEC.compObj_ofComputation M b p

variable {S : Sig} {N : ElgotModel V} (I : Interp S N)

/-- Interpret types in the existing signature interpretation. -/
abbrev vt := valObj N.toModel I.base
abbrev ct := compObj N.toModel I.base

theorem context_eq : (Γ : Ctx S) → vt I (context Γ) = I.ctx Γ
  | [] => rfl
  | a :: Γ => congrArg₂ (· ⊗ ·) (context_eq Γ) (valObj_ofValue _ _ a)

theorem stoup_eq : (Δ : Stoup S) → ct I (stoup Δ) = I.stp Δ
  | none => rfl
  | some p => compObj_ofComputation _ _ p

end Silmaril.SSA.HigherEEC
