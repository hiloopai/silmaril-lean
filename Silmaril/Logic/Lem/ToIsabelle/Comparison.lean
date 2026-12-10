module

public import Silmaril.Logic.Lem.ToIsabelle.Institution
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Comparison

public section

/-! # Explicit Pure binders and the HOL sequent translation -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core Isabelle

universe u
variable {n d : Nat} {F : Fragment} {Γ : Ctx n d} {a : Ty n}

/-- Opening the ambient context gives the shared compiler's exact syntax.
The default type in the substitution is unused. -/
theorem open_names (t : Term F Γ a) :
    (fits t).checked.term.subst (fun i => .fvar i ((ctx (frame t).types Γ)[i]?.getD .bool)) =
      (Lem.ToHOL.checked t).term :=
  Proofs.open_names t

/-- The explicit closure and the sequent closure have the same validity
in every Pure model. No coherence or judgment axiom is required. -/
theorem valid_compare (p : Core.Sentence F) (M : Pure.Model.{u} (frame p.body).sig) :
    Pure.Valid M (fits p.body).sentence ↔ Pure.Valid M (Isabelle.HOL.translate (Lem.ToHOL.sequent p)) :=
  Proofs.valid_compare p.body M

theorem viaHOL_iff (M : Core.Interpretation F) (p : Core.Sentence F) :
    family.holds M ((lower.ρ.app F).sen p) ↔ family.holds M ((viaHOL.ρ.app F).sen p) :=
  forall_congr' fun δ => valid_compare p (Isabelle.HOL.expand ((frame p.body).model M.terms δ))

theorem viaHOL_entails_iff (ps : Set (Core.Sentence F)) (p : Core.Sentence F) :
    (Core.plain.room F).Entails ps p ↔
      (family.plain.room F).Entails ((viaHOL.ρ.app F).sen '' ps) ((viaHOL.ρ.app F).sen p) :=
  Silmaril.Inst.Comorphism.entails_iff viaHOL viaHOL_expansive F ps p

/-- Exact validity for any structurally validated sequent, including
allocations that identify repeated occurrences of the same instance. -/
theorem validated_iff {T : TypeModel} {l : Lem.ToHOL.Layout n} {b : Lem.ToHOL.Binding F l}
    {t : Term F Γ .bool} {v : HOLLight.Tm} (e : Lem.ToHOL.Represents b 0 t v)
    (h : Lem.ToHOL.Fits l.types Γ []) (M : Model F) (δ : TyEnv n) :
    Pure.Valid (Isabelle.HOL.expand (b.model M δ)) (Isabelle.HOL.translate (e.sequent h)) ↔
      ∀ xs, t.eval M δ xs = true :=
  (Isabelle.HOL.translate_valid _ rfl _).trans (e.sat_iff h M δ)

/-- A custom allocator may reuse a slot. Validate the conclusion and each
premise structurally, then transfer an Isabelle proof via the HOL corridor. -/
theorem entails_of_sequent_proof {l : Lem.ToHOL.Layout n} {b : Lem.ToHOL.Binding F l}
    {t : Term F Γ .bool} {v : HOLLight.Tm} (e : Lem.ToHOL.Represents b 0 t v)
    (h : Lem.ToHOL.Fits l.types Γ []) {ps : Set (Core.Sentence F)}
    {Δ : Set (Institution.Metatheory.HOL.Seq l.sign)}
    (linked : ∀ s ∈ Δ, Lem.ToHOL.LinkedPremise b ps s)
    (proof : (logic.{0} Isabelle.HOL.axioms).Derives l.sign (Isabelle.HOL.translate '' Δ)
      (Isabelle.HOL.translate (e.sequent h))) :
    (Core.plain.room F).Entails ps t.close :=
  e.entails_of_entails h linked ((Isabelle.HOL.entails_iff Δ _).mpr
    (logic_sound Isabelle.HOL.axioms _ _ _ proof))

end Silmaril.Logic.Lem.ToIsabelle
