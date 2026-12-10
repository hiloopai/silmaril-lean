module

public import Silmaril.Logic.Lem.ToIsabelle.Assertions

@[expose] public section

/-! # Expand the shared HOL sequent family along the Isabelle/HOL bridge -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Isabelle Core

variable {n : Nat} {F : Fragment}

def component (l : Lem.ToHOL.Layout n) := (rooms.{0} Isabelle.HOL.axioms).obj l.sign

def modelExpansion (l : Lem.ToHOL.Layout n) (M : (Lem.ToHOL.family.room l).Mod) :
    (component l).Mod :=
  Isabelle.HOL.model M.as

theorem expansion_reduct (l : Lem.ToHOL.Layout n) (M : (Lem.ToHOL.family.room l).Mod) :
    (Isabelle.HOL.sequentCorridor l.sign).mod.obj (modelExpansion l M) = M := rfl

/-- Reuse exactly the HOL layouts, bindings and induced object models. -/
abbrev family := Lem.ToHOL.family.expanded (@component) (@modelExpansion)

/-- The postcomposition acts on arbitrary sequents, including local hypotheses. -/
noncomputable def fromHOL : Silmaril.Inst.Comorphism Lem.ToHOL.institution family.institution :=
  Lem.ToHOL.family.post (@component) (@modelExpansion)
    (fun l => Isabelle.HOL.sequentCorridor l.sign) (fun _ _ _ => expansion_reduct _ _)

theorem fromHOL_expansive : fromHOL.ModelExpansive :=
  Lem.ToHOL.family.post_modelExpansive _ _ _ (fun _ _ _ => expansion_reduct _ _)

/-- Keep the HOL compiler's free names and translate the resulting sequent. -/
noncomputable def viaHOL : Silmaril.Inst.Comorphism Core.institution family.institution :=
  Silmaril.Inst.Comorphism.comp Lem.ToHOL.lower fromHOL

theorem viaHOL_expansive : viaHOL.ModelExpansive :=
  Silmaril.Inst.Comorphism.ModelExpansive.comp Lem.ToHOL.lower_modelExpansive fromHOL_expansive

theorem viaHOL_sentence (p : Core.Sentence F) :
    (viaHOL.ρ.app F).sen p = family.atBinding (Lem.ToHOL.binding p.body)
      (Isabelle.HOL.translate (Lem.ToHOL.sequent p)) := rfl

/-- The representation-based compiler specializes to this same comorphism. -/
theorem viaHOL_eq_lowerVia :
    viaHOL = Lem.ToHOL.lowerVia family (fun l => l) (fun b => b)
      (fun l => Isabelle.HOL.sequentCorridor l.sign) (fun _ _ => rfl)
      (fun p M δ => ⟨(Lem.ToHOL.binding p.body).representation M.terms δ⟩) := rfl

end Silmaril.Logic.Lem.ToIsabelle
