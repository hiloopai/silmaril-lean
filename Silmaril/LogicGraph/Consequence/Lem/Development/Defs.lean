module

public import Silmaril.LogicGraph.Consequence.Lem.Defs
public import Silmaril.Logic.Lem.Development.Elimination.Thms
public import Silmaril.Logic.Lem.Development.Examples.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances

/-! # Definition-constrained Lem and its target rooms -/

@[expose] public section

namespace Silmaril.LogicGraph.Consequence.Lem.Developments

open Silmaril.Logic.Lem.Development
open Silmaril.Consequence Silmaril.Project.Shapes.Consequence

abbrev room (S : Signature) := plain.room S
abbrev holRoom (S : Signature) := hol.I.obj S
noncomputable abbrev hol4Room (V : Logic.HOL4.FromLem.Family.Supply) (S : Signature) := (hol4 V).I.obj S
abbrev isabelleRoom (S : Signature) := isabelle.I.obj S

silmaril institution logic.lem.development := Silmaril.Logic.Lem.Development.institution
  (title := "Lem assertions over defined environments and name-preserving embeddings")
silmaril room logic.lem.development.room := room
  (institution := "logic.lem.development")
silmaril corridor logic.lem.development.restrict := Silmaril.Logic.Lem.Development.restrict
  (from := "logic.lem.core.room")
  (title := "Keep Core assertions and restrict interpretations by development obligations")
silmaril corridor logic.lem.development.elimination := Silmaril.Logic.Lem.Development.elimination
  (from := "logic.lem.development.room")
  (facts := [Silmaril.Logic.Lem.Development.elimination_expansive])
  (title := "Eliminate definitions back to the imports of a history without primitive installations")

silmaril institution logic.lem.development.hol := Silmaril.Logic.Lem.Development.hol
  (title := "Induced HOL sequents with development-admitted reducts")
silmaril institution logic.lem.development.hol4 := Silmaril.Logic.Lem.Development.hol4
  (title := "Induced HOL4 rooms with development-admitted reducts")
silmaril institution logic.lem.development.isabelle := Silmaril.Logic.Lem.Development.isabelle
  (title := "Linked Isabelle/HOL judgments with development-admitted reducts")

silmaril room logic.lem.development.hol.room := holRoom
  (institution := "logic.lem.development.hol")
silmaril room logic.lem.development.hol4.room := hol4Room
  (institution := "logic.lem.development.hol4")
silmaril room logic.lem.development.isabelle.room := isabelleRoom
  (institution := "logic.lem.development.isabelle")

silmaril comorphism logic.lem.development.to_hol := Silmaril.Logic.Lem.Development.toHOL
  (facts := [Silmaril.Logic.Lem.Development.hol_expansive])
silmaril comorphism logic.lem.development.to_hol4 := Silmaril.Logic.Lem.Development.toHOL4
  (facts := [Silmaril.Logic.Lem.Development.hol4_expansive])
silmaril comorphism logic.lem.development.to_isabelle := Silmaril.Logic.Lem.Development.toIsabelle
  (facts := [Silmaril.Logic.Lem.Development.isabelle_expansive])

open Logic.Lem.Development.Examples.Open (env premise conclusion consequence definition_needed)

def fragment := env.frag
def bare := roomSeq (coreRoom fragment)
def defined := roomSeq (room env)

silmaril consequence_system logic.consequence.lem.development.bare := bare
  (room := "logic.lem.core.room")
  (room_at := "Silmaril.LogicGraph.Consequence.Lem.Developments.fragment") (reading := "semantic")
silmaril consequence_system logic.consequence.lem.development.defined := defined
  (room := "logic.lem.development.room")
  (room_at := "Silmaril.Logic.Lem.Development.Examples.Open.env") (reading := "semantic")

silmaril instance logic.consequence.lem.development.restricts (expect := THM)
  (title := "All-model Core consequence holds in the defined environment") :=
  silmaril.shapes.consequence.translates_at (S := bare) (T := defined) (f := id) (g := id)
@[answers "logic.consequence.lem.development.restricts" thm]
theorem restricts : ∀ Γ p, TranslatesAt bare defined id id Γ p :=
  fun _ _ h M hp => h M.val hp

silmaril instance logic.consequence.lem.development.reflects (expect := CSA)
  (title := "Does consequence in a defined environment reflect bare Core consequence?") :=
  silmaril.shapes.consequence.reflects_at (S := bare) (T := defined) (f := id) (g := id)
@[answers "logic.consequence.lem.development.reflects" csa]
theorem fails_reflection : ∃ Γ p, ¬ ReflectsAt bare defined id id Γ p :=
  ⟨[premise], conclusion, fun h => definition_needed fun M hp =>
    h (fun N hn => consequence N (fun _ he => hn _ (List.mem_singleton.mpr he)))
      M (fun _ he => hp _ (List.mem_singleton.mp he))⟩

end Silmaril.LogicGraph.Consequence.Lem.Developments
