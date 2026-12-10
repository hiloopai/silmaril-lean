module

public import Silmaril.Logic.Lem.ToHOL.Examples
public import Silmaril.Logic.Consequence.Institution.Thms
public import Silmaril.LogicGraph.Nodes.Logic.Defs
public import Silmaril.Project.Shapes.Consequence.Defs

/-! # Lem and standard HOL in the logic graph

Register the comorphism into the induced family. At a two-slot
specialization, register the consequence translation *from* all standard
HOL models and a counterexample to reflection. -/

@[expose] public section

namespace Silmaril.LogicGraph.Consequence.Lem

open Silmaril.Logic.Lem Silmaril.Consequence Silmaril.Project.Shapes.Consequence
open Silmaril.Logic.Institution (Corridor)

abbrev coreRoom (F : Core.Fragment) := Core.plain.room F
abbrev inducedRoom (F : Core.Fragment) := ToHOL.family.plain.room F

def corridor (F : Core.Fragment) : Corridor (coreRoom F) (inducedRoom F) := ToHOL.lower.ρ.app F

theorem expansive (F : Core.Fragment) : (corridor F).ModelExpansive := ToHOL.lower_modelExpansive F

silmaril institution logic.lem.core.institution := Silmaril.Logic.Lem.Core.institution
  (title := "Total linked Lem assertions over scheme-preserving fragment maps")
silmaril institution logic.lem.to_hol.institution := Silmaril.Logic.Lem.ToHOL.institution
  (title := "HOL sequents in families induced by Lem interpretations")
silmaril room logic.lem.core.room := coreRoom
  (institution := "logic.lem.core.institution")
silmaril room logic.lem.to_hol.room := inducedRoom
  (institution := "logic.lem.to_hol.institution")
silmaril comorphism logic.lem.to_hol.lower := Silmaril.Logic.Lem.ToHOL.lower
  (facts := [Silmaril.Logic.Lem.ToHOL.lower_modelExpansive])
  (title := "Specialize each Lem assertion into a linked HOL sequent")
silmaril corridor logic.lem.to_hol.corridor := corridor
  (facts := [expansive])
  (title := "Lem to induced HOL sequents at a fixed fragment")

open ToHOL.Examples (flags table bind s₀ s₁)

def signature := table.sign
def standard := roomSeq (Logic.Institution.Metatheory.HOL.room.{0} signature)
def induced := roomSeq (inducedRoom flags)
def linked := ToHOL.family.atBinding (bind true)

silmaril consequence_system logic.consequence.lem.hol.standard := standard
  (room := "logic.institution.metatheory.hol.room")
  (room_at := "Silmaril.LogicGraph.Consequence.Lem.signature") (reading := "semantic")
  (title := "Standard HOL consequence over two Boolean constants")
silmaril consequence_system logic.consequence.lem.hol.induced := induced
  (room := "logic.lem.to_hol.room")
  (room_at := "Silmaril.Logic.Lem.ToHOL.Examples.flags") (reading := "semantic")
  (title := "Consequence over coherent families for the Lem flag fragment")

silmaril instance logic.consequence.lem.hol.specializes (expect := THM)
  (title := "All-model HOL consequence holds under the common linkage") :=
  silmaril.shapes.consequence.translates_at
  (S := standard) (T := induced) (f := List.map linked) (g := linked)
@[answers "logic.consequence.lem.hol.specializes" thm]
theorem specializes : ∀ Γ φ, TranslatesAt standard induced (List.map linked) linked Γ φ :=
  (ToHOL.family.specialize (bind true)).sound

silmaril instance logic.consequence.lem.hol.reflects (expect := CSA)
  (title := "Does linking both slots to one instance reflect all-model consequence?") :=
  silmaril.shapes.consequence.reflects_at
  (S := standard) (T := induced) (f := List.map linked) (g := linked)
@[answers "logic.consequence.lem.hol.reflects" csa]
theorem fails_reflection : ∃ Γ φ, ¬ ReflectsAt standard induced (List.map linked) linked Γ φ :=
  ⟨[s₀], s₁, fun h => ToHOL.Examples.unrestricted_fails fun M hp =>
    h (fun N hn δ => (ToHOL.Examples.agree N.terms δ).mp (hn _ (List.mem_singleton_self _) δ))
      M (fun _ hm => hp _ (List.mem_singleton.mp hm))⟩

end Silmaril.LogicGraph.Consequence.Lem
