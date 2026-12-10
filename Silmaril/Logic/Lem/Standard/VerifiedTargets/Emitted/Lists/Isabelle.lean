module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Source
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Independent list and Boolean operations in the Isabelle ground slots -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists

open Core
open scoped Shallow

theorem add_uses : Lem.ToHOL.refs (addCert true).term = [consRef true, consRef true] := by lem_rfl
theorem claim_uses : Lem.ToHOL.refs (claimCert true).term = [firstRef true] := by lem_rfl

/-- On the two schemes in the readback table use list construction
and first projection. Neither operation consults the linked runtime. -/
def schemeModel (T : TypeModel) (F : Fragment) : @Model T F :=
  fun s _ =>
    if h : s = Recursion.Spine.Cons.scheme then h.symm ▸ (fun _ => List.cons)
    else if h : s = (⟨0, first⟩ : Scheme) then h.symm ▸ (fun _ x _ => x)
    else fun δ => (s.body.denote δ).point

attribute [local irreducible] project

noncomputable def operations : @Model (world true).types (world true).frag :=
  schemeModel (world true).types (world true).frag

theorem constructor_equation :
    letI := (world true).types
    (consRef true).eval operations Fin.elim0 = (consRef true).eval (world true).runtime Fin.elim0 := by lem_rfl

theorem projection_equation :
    letI := (world true).types
    (firstRef true).eval operations Fin.elim0 = (firstCert true).term.value (world true).runtime Fin.elim0 := by
  lem_rfl

attribute [local irreducible] addCert firstCert claimCert

variable {a : Ty 0} (x : Term (world true).frag Fin.elim0 a)

noncomputable def model := (Lem.ToHOL.binding x).model operations Fin.elim0

/-- Transport the two primitive equations to all occurrence slots. -/
noncomputable def represents (same : ∀ r ∈ Lem.ToHOL.refs x,
    letI := (world true).types
    r.eval operations Fin.elim0 = r.eval (world true).runtime Fin.elim0) :
    Lem.ToHOL.Representation (Lem.ToHOL.binding x) (world true).runtime Fin.elim0 (model x) :=
  let R := (Lem.ToHOL.binding x).representation operations Fin.elim0
  ⟨R.encode, R.bool, R.app, fun ρ _ r hr => (same r (List.mem_of_getElem? hr)) ▸ R.slot ρ hr⟩

noncomputable def addRep := represents (addCert true).term (by
  rw [add_uses]
  simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self, forall_eq] using constructor_equation)

private theorem first_instance :
    letI := (world true).types
    (kept true).term.value (world true).runtime Fin.elim0 = (firstRef true).eval (world true).runtime Fin.elim0 := by
  lem_rfl

noncomputable def claimRep := represents (claimCert true).term (by
  rw [claim_uses, List.forall_mem_singleton]
  have h := (firstCert true).value (Development.adaptedModel (build true)).property
  exact (projection_equation.trans h).trans first_instance)

theorem isabelle_add (ρ : HOLLight.TypeValuation.{0}) (ν : HOLLight.FreeEnv (model (addCert true).term) ρ) :
    let x := (addCert true).term
    (Lem.ToHOL.checked x).denote (model x) ρ ν .empty =
      addRep.encode ρ ((Lem.ToHOL.represents_term x).covers (Lem.ToHOL.fits x).covers)
        (fun (a b : Bool) (xs : List Bool) => a :: b :: xs) :=
  ((addCert true).isabelle (Development.adaptedModel (build true)).property addRep ρ ν).trans
    (congrArg _ (add_value true))

theorem isabelle_claim :
    let x := (claimCert true).term
    Isabelle.Pure.Valid (Isabelle.HOL.expand (model x)) (ToIsabelle.fits x).sentence :=
  (Checked.isabelle_claim (Development.adaptedModel (build true)).property
    (claimCert true) (Isabelle.HOL.model _) claimRep).mpr (keep_true true)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists
