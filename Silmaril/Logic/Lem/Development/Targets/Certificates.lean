module

public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.ToIsabelle.Comparison
import Silmaril.Proofs.Logic.Lem.Development.Targets

/-! # Using finite target proofs over a development

Check the additional assumptions together in the same component.
A presented law and a linked premise are two sources of such facts. -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core
open Institution.Metatheory.HOL (room Seq Derivable)

variable {S : Signature} {n d : Nat} {Γ : Ctx n d} {p : Term S.frag Γ .bool}
  {ps : Set (Sentence S.frag)}

namespace Sequents

open Lem.ToHOL

variable {l : Layout n} {b : Binding S.frag l} {u : HOLLight.Tm}
  {Δ : Set (Seq l.sign)}

/-- Facts in the presentation can be used at their exact linkage.
Other hypotheses must be backed by a premise. -/
def Justified (b : Binding S.frag l) (ps : Set (Sentence S.frag)) (s : Seq l.sign) : Prop :=
  family.atBinding b s ∈ S.contract.laws ∨ LinkedPremise b ps s

theorem justified_holds (M : S.Model) (hp : ∀ q ∈ ps, q.holds M.val) {s : Seq l.sign}
    (h : Justified b ps s) : family.holds M.val (family.atBinding b s) := by
  rcases h with law | ⟨_, _, _, _, e, fit, hq, rfl⟩
  · exact M.property.2 _ law
  · exact fun δ => (e.sat_iff fit M.val.terms δ).mpr (hp _ hq δ)

variable (e : Represents b 0 p u) (fit : Fits l.types Γ [])
  (use : ∀ s ∈ Δ, Justified b ps s)

include use in
theorem of_entails (proof : (room.{0} l.sign).Entails Δ (e.sequent fit)) :
    (plain.room S).Entails ps p.close :=
  fun M hp δ => (e.sat_iff fit M.val.terms δ).mp
    (proof _ fun s hs => justified_holds M hp (use s hs) δ)

include use in
theorem of_hol (proof : Derivable l.sign Δ (e.sequent fit)) :
    (plain.room S).Entails ps p.close :=
  of_entails e fit use (Institution.Metatheory.HOL.logic_sound _ _ _ proof)

include use in
theorem of_isabelle (proof : (Isabelle.logic.{0} Isabelle.HOL.axioms).Derives l.sign
    (Isabelle.HOL.translate '' Δ) (Isabelle.HOL.translate (e.sequent fit))) :
    (plain.room S).Entails ps p.close :=
  of_entails e fit use ((Isabelle.HOL.entails_iff Δ _).mpr
    (Isabelle.logic_sound Isabelle.HOL.axioms _ _ _ proof))

/-- Borrow a kernel proof of the defined Boolean term from its body. -/
theorem of_equation (x y : Term S.frag Γ .bool) (law : equation x y ∈ S.contract.laws) :
    (plain.room S).Entails {y.close} x.close := by
  apply of_hol (Equation.represents_left x y) (Equation.fits x y) _ (Target.Proofs.of_equation x y)
  rintro _ (rfl | rfl)
  exacts [Or.inl law, Or.inr ⟨_, _, _, _, Equation.represents_right x y, _, rfl, rfl⟩]

end Sequents

open HOL4.FromLem.Family (Layout Binding Segment sentenceAt sat_at model)

/-- Validate the hypotheses on the generated HOL4 slots. Only admitted
interpretations of the premises need to satisfy them. -/
theorem of_hol4 {l : Layout n} (b : Binding S.frag l) (k : Nat)
    (fit : Segment Ref.type l.table.slots k (Lem.ToHOL.refs p))
    (uses : Segment id b.refs k (Lem.ToHOL.refs p)) (H : List (HOL4.Sentence l.sig))
    (valid : ∀ M : S.Model, (∀ q ∈ ps, q.holds M.val) → ∀ δ s, s ∈ H →
      (HOL4.room l.sig).Sat (.mk (model (l := l) b M.val.terms δ)) s)
    (proof : HOL.Proves HOL.emptyBound (H.map fun s => s.lower.tm) (sentenceAt l k p fit).lower.tm) :
    (plain.room S).Entails ps p.close :=
  fun M hp δ => (sat_at (l := l) b M.val.terms δ p k fit uses).mp
    (HOL4.proves_sound proof _ (valid M hp δ))

end Silmaril.Logic.Lem.Development
