module

public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Inline
public import Silmaril.Logic.Lem.ToIsabelle.Assertions
public import Silmaril.Logic.Isabelle.HOL.Native.Derivation
import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Boolean.Names

@[expose] public section

/-! # Exact transfer to the checked Lem Boolean interpretation -/

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean

open Core Isabelle
open Library.Boolean (world)
open Isabelle.HOL.Native (theory)

universe u

variable {d : Nat} {Γ : Ctx 0 d} {t : Term world.frag Γ .bool}
  (c : Inlined.{u} Γ t.erase) (T : TypeModel) (M : HOLLight.Model.{u} sign.sig)

/-- Includes false results, independently of the target model. -/
theorem Inlined.eval_iff (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv M ρ)
    (xs : Env Fin.elim0 Γ) (h : Names ν xs) (b : Bool) :
    HOLLight.Eval M ρ ν .empty c.target.term .bool (.up b) ↔ t.eval world.model Fin.elim0 xs = b := by
  have e := c.eval M ρ ν xs h
  rw [Term.erase_injective c.erases] at e
  exact ⟨fun k => congrArg ULift.down (e.unique k), fun k => k ▸ e⟩

/-- Boolean locals can be read or assigned independently in the free HOL
environment. Unused locals of other types have pointed carriers. -/
theorem Inlined.valid_iff :
    Pure.Valid (Isabelle.HOL.expand M) c.sentence ↔ ∀ xs, t.eval (@world.model T) Fin.elim0 xs = true :=
  Proofs.valid_iff c

/-- Linking more definitions preserves the meaning of an already
resolved expression, even when a later scope shadows its spelling. -/
theorem Inlined.extended_iff {v : Elaboration.World} (f : Elaboration.Extension world v) :
    Pure.Valid (Isabelle.HOL.expand M) c.sentence ↔
      ∀ xs, (t.map f.hom).eval (@v.model T) Fin.elim0 xs = true := by
  simp only [Term.eval_map, Elaboration.Extension.reduct]
  exact c.valid_iff T M

/-- The designated runtime of a checked extension restricts to the
original Bool implementation on the original carriers. -/
theorem Inlined.runtime_iff {v : Elaboration.World} (f : Elaboration.Extension world v) :
    Pure.Valid (Isabelle.HOL.expand M) c.sentence ↔
      ∀ xs, @Term.eval _ world.types _ (v.runtimeAt f.types_eq) Fin.elim0 _ _ _ (t.map f.hom) xs = true := by
  simp only [Term.eval_map, Elaboration.Extension.runtime_reduct]
  exact c.valid_iff world.types M

/-- Compare native terms in the empty signature with the generic
occurrence compiler in its linked model. The two signatures can differ. -/
theorem Inlined.compare :
    Pure.Valid (Isabelle.HOL.expand M) c.sentence ↔
      Pure.Valid (Isabelle.HOL.expand ((frame t).model (@world.model T) Fin.elim0)) (fits t).sentence :=
  (c.valid_iff T M).trans ((fits t).valid_iff _ _).symm

/-- Extra global premises must hold in the same model. Local premises
are discharged inside the proof. -/
theorem Inlined.transfer {E : Set (Pure.Sentence sign)}
    (proof : Derivation.Proof (theory.obj sign) E [] [] c.sentence.val)
    (premises : ∀ φ ∈ E, Pure.Valid (Isabelle.HOL.expand M) φ) :
    ∀ xs, t.eval (@world.model T) Fin.elim0 xs = true :=
  (c.valid_iff T M).mp fun ρ ν π => proof.derives.sound _
    (fun φ h => h.elim (Isabelle.HOL.Native.expand_models M φ) (premises φ)) ρ ν π .empty (by simp)

open Library.Boolean (Op)

/-- Every truth-table input is in the executable profile. -/
def applied (o : Op) (x y : Bool) : Inlined.{u} Fin.elim0 (o.applied x y).erase :=
  (inline? _ _).get (by cases o <;> cases x <;> cases y <;> rfl)

/-- The same result as the first matching row or checked body given
by Library.Boolean.Equation.realizes, in any initial-signature model. -/
theorem applied_iff (o : Op) (x y z : Bool) (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv M ρ) :
    HOLLight.Eval M ρ ν .empty (applied.{u} o x y).target.term .bool (.up z) ↔ z = o.result x y :=
  ((applied o x y).eval_iff TypeModel.unit M ρ ν (fun i => i.elim0) (fun i => i.elim0) z).trans
    ((iff_of_eq (congrArg (· = z) (@Library.Boolean.Op.eval TypeModel.unit o x y))).trans eq_comm)

end Silmaril.Logic.Lem.ToIsabelle.Boolean
