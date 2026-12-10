module

public import Silmaril.Logic.Isabelle.Logics.FOL.Coding.Thms
public import Silmaril.Logic.Isabelle.Logics.FOL.Semantics.Thms
public import Silmaril.Logic.Isabelle.Logics.Ground.Thms

/-! # Isabelle/FOL native rules and ordinary first-order interpretations -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.FOL

open Institution.Examples
universe u

theorem sound {Γ j} (d : system.derives Γ j) (M : Model) (h : ∀ p ∈ Γ, p.ValidIn M) :
    j.ValidIn M :=
  Consequence.DerivationSystem.derives_soundFor locallySound _ _ d M h

theorem sat_iff (M : UFOL.Structure signature) (P : Formula 0) :
    (UFOL.institution.obj signature).Sat M P.toUFOL ↔ holds (models M) Fin.elim0 P :=
  holds_toUFOL M _ P

/-- At every scope, each round trip preserves the meaning of the original formula. -/
theorem roundtrip {k} (M : UFOL.Structure signature) (η : Fin k → M.carrier) (P : Formula k) :
    holds (models M) η (Formula.ofUFOL P.toUFOL) ↔ holds (models M) η P :=
  (holds_ofUFOL M η _).trans (holds_toUFOL M η P)

theorem ufol_roundtrip {k} (M : UFOL.Structure signature) (η : Fin k → M.carrier)
    (P : UFOL.Formula signature k) :
    (Formula.ofUFOL P).toUFOL.Holds M η ↔ P.Holds M η :=
  (holds_toUFOL M η _).trans (holds_ofUFOL M η P)

/-- Shared quotation of whole scoped sequents, also used by IFOL and ZF. -/
abbrev sentence := Ground.sentence code

/-- Ground instances of the object rules over the shared sequent coding. -/
def axioms : Isabelle.Axioms := Ground.axioms system FOL.code

abbrev inst := Isabelle.family.{u}.obj axioms

abbrev fromNative := Ground.fromNative.{u} system FOL.code

noncomputable abbrev fragmentIso := Ground.fragmentIso.{u} system FOL.code

theorem modelExpansive : fromNative.{u}.ModelExpansive := Ground.modelExpansive system FOL.code

theorem axioms_ne_bot : axioms ≠ ⊥ :=
  Ground.rules_ne_bot sentence (D := system) (Step.refl (Γ := []) (a := .var (0 : Fin 1)))

theorem derives_iff (Γ : List FOL.Seq) (j : FOL.Seq) :
    system.derives Γ j ↔ (Isabelle.logic.{0} axioms).Derives Ground.signature
      (FOL.sentence '' {p | p ∈ Γ}) (FOL.sentence j) :=
  Ground.derives_iff system FOL.code Γ j

/-- Truth is computed by the existing UFOL natural deduction semantics. -/
def ufolValid (N : UFOL.Structure signature) (j : Seq) := j.toUFOL.ValidIn N

theorem ufolLocallySound : system.LocallySound ufolValid :=
  fun N r ps j h hs => (validIn_toUFOL N j).2
    (locallySound (models N) r ps j h (fun p hp => (validIn_toUFOL N p).1 (hs p hp)))

/-- On truth sets of ordinary structures, with the encoded sequents as sentences. -/
noncomputable abbrev ufolIso := Ground.concreteIso.{u} code ufolLocallySound

noncomputable abbrev expandUFOL (N : UFOL.Structure signature) :=
  Ground.expand.{u} system code (Ground.theoryOf ufolLocallySound N)

theorem sat_expandUFOL (N : UFOL.Structure signature) (j : Seq) :
    ((Isabelle.rooms.{u} axioms).obj Ground.signature).Sat (expandUFOL N) (sentence j) ↔
      j.toUFOL.ValidIn N :=
  Ground.concrete_iff code ufolLocallySound N j

end Silmaril.Logic.Isabelle.Logics.FOL
