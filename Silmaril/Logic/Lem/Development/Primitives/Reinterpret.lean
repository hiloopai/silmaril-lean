module

public import Silmaril.Logic.Lem.Development.Definitions.Thms

/-! # Validating a reinterpretation on the primitive instances used by a claim -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core

variable {F G : Fragment}

/-- Each candidate assignment is represented by some reference assignment.
Only instances in this assertion are checked. The representation fields
compare carriers, application, Boolean values and primitive slots. -/
def CoversInstances (p : Sentence F) (reference candidate : Interpretation F) : Prop :=
  let b := Lem.ToHOL.binding p.body
  ∀ ε, ∃ δ, Nonempty (Lem.ToHOL.Representation b reference.terms δ (b.model candidate.terms ε))

/-- On the same carriers, compare only the instances used by this assertion. -/
theorem CoversInstances.of_slots (p : Sentence F) {T : TypeModel} (M N : Model F)
    (slots : ∀ δ r, r ∈ (ToHOL.binding p.body).refs → r.eval M δ = r.eval N δ) :
    CoversInstances p ⟨T, M⟩ ⟨T, N⟩ := by
  refine fun δ => ⟨δ, ⟨{ (ToHOL.binding p.body).representation N δ with slot := fun ρ _ r hr => ?_ }⟩⟩
  rw [slots δ r (List.mem_of_getElem? hr)]
  exact (ToHOL.binding p.body).eval_global N δ ρ hr

/-- Fix the nominal carriers and only the primitive instances in this
sentence, including every assignment to its type parameters. -/
def matchingSlots (M : Interpretation F) (p : Sentence F) : Contract F :=
  ⟨{N | ∃ K : @Model M.types F, N = ⟨M.types, K⟩ ∧
      letI := M.types
      ∀ δ r, r ∈ (ToHOL.binding p.body).refs → r.eval M.terms δ = r.eval K δ}, ∅⟩

theorem matchingSlots_self (M : Interpretation F) (p : Sentence F) :
    M ∈ (matchingSlots M p).admitted :=
  ⟨⟨M.terms, rfl, fun _ _ _ => rfl⟩, fun _ h => h.elim⟩

theorem CoversInstances.of_matchingSlots {M N : Interpretation F} {p : Sentence F}
    (h : N ∈ (matchingSlots M p).admitted) : CoversInstances p M N := by
  obtain ⟨K, rfl, slots⟩ := h.1
  exact .of_slots p M.terms K slots

theorem CoversInstances.holds {p : Sentence F} {M N : Interpretation F}
    (h : CoversInstances p M N) (hp : p.holds M) : p.holds N := by
  intro ε
  obtain ⟨δ, ⟨R⟩⟩ := h ε
  exact ((Lem.ToHOL.represents_term p.body).sat_iff (Lem.ToHOL.fits _) N.terms ε).mp
    ((R.sat_iff (Lem.ToHOL.represents_term _) (Lem.ToHOL.fits _)).mpr (hp δ))

/-- Transfer a consequence across two contracts on the same resolved
vocabulary. One reference model must work for every premise together.
Instance coverage runs backwards for premises and forwards for the goal. -/
theorem entails_of_represented (u : Elaboration.World) (A B : Contract u.frag)
    (ps : Set (Sentence u.frag)) (q : Sentence u.frag)
    (cover : ∀ N ∈ B.admitted, ∃ M ∈ A.admitted,
      (∀ p ∈ ps, CoversInstances p N M) ∧ CoversInstances q M N)
    (h : (plain.room ⟨u, A⟩).Entails ps q) :
    (plain.room ⟨u, B⟩).Entails ps q := by
  intro N hn
  obtain ⟨M, hm, back, goal⟩ := cover N.val N.property
  exact goal.holds (h ⟨M, hm⟩ fun p hp => (back p hp).holds (hn p hp))

/-- Compare just the old primitives after certified definition elimination.
This also permits different nominal type interpretations. -/
theorem reinterpret (ds : Definitions F G) (p : Sentence (F.sum G)) {M N : Interpretation F}
    (h : CoversInstances (Directives.Inline.eliminate ds p) M N)
    (hp : p.holds (Directives.Inline.extend ds M)) :
    p.holds (Directives.Inline.extend ds N) :=
  (Directives.Inline.holds_eliminate ds N p).mp
    (h.holds ((Directives.Inline.holds_eliminate ds M p).mpr hp))

end Silmaril.Logic.Lem.Development
