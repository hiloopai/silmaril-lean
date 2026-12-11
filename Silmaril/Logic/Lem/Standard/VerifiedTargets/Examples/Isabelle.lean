module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Source
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Thms

/-! # A standard model for the Isabelle selection and a counterinterpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples

open Core
attribute [local irreducible] project

abbrev one : Term (world true).frag Fin.elim0 mono := .global (ref true)
abbrev layout := Lem.ToHOL.layout one
abbrev binding := Lem.ToHOL.binding one

/-- Interpret the single ground slot independently of the Lem runtime. -/
def listModel (op : Bool → List Bool → List Bool) : HOLLight.Model.{0} layout.sig where
  typeOp _ _ := ⟨List Bool, inferInstance⟩
  constant
    | 0, _, hs, _ => (Option.some.inj hs) ▸ (fun (b : ULift Bool) xs => op b.down xs)
    | _k + 1, _, hs, _ => nomatch hs

def convert (op : Bool → List Bool → List Bool) :
    Lem.ToHOL.AtomEquiv (world true).types layout Fin.elim0 (listModel op) :=
  fun a ha => (List.mem_singleton.mp (show a ∈ [.list .bool] from ha)).symm ▸ Equiv.refl _

theorem ref_value : @Ref.eval _ (world true).types _ (world true).runtime Fin.elim0 (ref true) =
    @List.cons Bool := by
  change (world true).runtime _ (cons true).symbol (fun _ => ⟨Bool, false⟩) = _
  exact cons_value true _

def representsCons : Lem.ToHOL.Representation binding (world true).runtime Fin.elim0 (listModel List.cons) :=
  Lem.ToHOL.Representation.ofAtoms binding _ (convert _) (by
    rintro ρ (_ | k) r hr
    · cases Option.some.inj hr; rw [ref_value]
      exact .user (binding.lookup hr) (layout.valid.lookup (binding.lookup hr)) rfl (by simp)
    · nomatch hr)

/-- Read the value in the independently interpreted HOL carrier, with
the judgment layer provided by `Isabelle.HOL.expand`. -/
theorem isabelle_prepend (ρ : HOLLight.TypeValuation.{0}) (ν : HOLLight.FreeEnv (listModel List.cons) ρ) :
    letI := (world true).types
    (Lem.ToHOL.checked one).denote (listModel List.cons) ρ ν .empty =
      representsCons.encode ρ (binding.covers (List.mem_singleton_self (ref true)))
        ((body true).value (world true).runtime Fin.elim0) := by
  have h := selected_eval (project true).development (body true) Fin.elim0 (fun i => i.elim0)
  erw [selectedTerm, retained] at h
  exact (representsCons.denote (Δ := []) ρ (Lem.ToHOL.represents_term one) (Lem.ToHOL.fits one) ν .empty).trans
    (congrArg _ h)

/-- In the canonical component the two actual named claims have opposite
truth values, even though both retain the same foreign printer. -/
theorem isabelle_outcome (yes : Bool) :
    let q := claim true yes
    let t := selectedTerm (project true).development q.claim.term
    Isabelle.Pure.Valid (Isabelle.HOL.expand ((ToIsabelle.frame t).model (world true).runtime Fin.elim0))
      (ToIsabelle.fits t).sentence ↔ yes = true :=
  (isabelle_named (claim true yes) (Isabelle.HOL.model _)
    ((ToIsabelle.frame _).binding.representation _ _)).trans (iff_of_eq (congrArg (· = true) (outcome true yes)))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples
