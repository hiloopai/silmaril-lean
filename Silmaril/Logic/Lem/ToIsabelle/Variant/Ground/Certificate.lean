module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Saved
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Variant.Ground.Saved
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Kernel-checked translations and refusals on the actual saved bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved
open Datatype.Indexed.Ground.Client
open scoped Shallow
set_option maxRecDepth 30000
attribute [local irreducible] before after ids imported?

theorem accepted : bud?.isSome ∧ fallen?.isSome ∧ (garden? "plant").isSome ∧ (garden? "swap").isSome :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl⟩

def bud := bud?.get accepted.1
def fallen := fallen?.get accepted.2.1
def plant := (garden? "plant").get accepted.2.2.1
def swap := (garden? "swap").get accepted.2.2.2

theorem bud_generated :
    Generated ids rules (.arr .bool root) bud.src.body.erase bud.dst.body.erase :=
  checkSaved?_generated ids rules _ _ bud (Option.some_get accepted.1).symm

theorem plant_generated :
    ∃ rs, imported? = some rs ∧ Generated ids rs (.arr .bool root) plant.src.body.erase plant.dst.body.erase := by
  have ok : garden? "plant" = some plant := (Option.some_get accepted.2.2.1).symm
  simp only [garden?, bind, Option.bind_eq_some_iff] at ok
  exact ok.imp fun rs h => ⟨h.1, checkSaved?_generated (w := sw) (v := tw) ids rs _ _ plant h.2⟩

attribute [local irreducible] bud fallen plant swap

theorem plant_eq (b : Bool) :
    (ids.maps Programs.v).back (tw.runtime _ plant.dst.sym Fin.elim0 b) = sw.runtime _ plant.src.sym Fin.elim0 b :=
  congrFun plant.symbols b

/-- For every Boolean input, the checked functions disagree on both sides.
Pull the distinction back along the injective carrier coordinate. -/
theorem garden_distinct (b : Bool) :
    sw.runtime _ plant.src.sym Fin.elim0 b ≠ sw.runtime _ swap.src.sym Fin.elim0 b ∧
      tw.runtime _ plant.dst.sym Fin.elim0 b ≠ tw.runtime _ swap.dst.sym Fin.elim0 b := by
  have h := Proofs.different plant.dst swap.dst b
  exact ⟨fun e => h ((ids.maps Programs.v).back.injective ((plant_eq b).trans (e.trans (congrFun swap.symbols b).symm))), h⟩

/-- Reflect the refutation of the Isabelle function equation using the
programs extracted from the two automatic checks. -/
theorem garden_false :
    ¬family.holds (Development.runtime sw) (comparison plant.src.body swap.src.body) ∧
      ¬family.holds (Development.runtime tw) (comparison plant.dst.body swap.dst.body) := by
  have h := Proofs.equation_false plant.dst swap.dst
  exact ⟨fun e => h ((client_equation_iff plant.program swap.program).mpr e), h⟩

/-- Separate missing bodies and wrong types from rejection of a known input. -/
def atTypes? {w v : Elaboration.World} {n} (ns : Names w.types v.types n) (a : Shape n)
    (p q : Elaboration.Key) (test : Core.Linked w.frag 0 0 → Core.Linked v.frag 0 0 → Bool) : Option Bool := do
  let ⟨x, s⟩ ← load? w p
  let ⟨y, t⟩ ← load? v q
  guard (x == a.type ns.src && y == a.type ns.dst)
  return test s.body.erase t.body.erase

/-- The same result type and two individually translatable definitions
are insufficient when one changes the order of the branches. -/
def crossed? : Option Bool :=
  imported?.bind fun rs => atTypes? (w := sw) (v := tw) ids (.arr .bool root)
    ["Garden", "plant"] ["Garden", "swap"] fun s t => (checkTerms? (w := sw) (v := tw) ids rs (.arr .bool root) s t).isSome

theorem crossed_rejected : crossed? = some false := by lem_rfl

theorem wrong_channel : (check? (constructors .published ++ data) "bud" (.arr .bool root)).isNone := by lem_rfl

theorem wrong_type : (check? rules "bud" (.arr .bool child)).isNone := by lem_rfl

def readerRules := Binding.cond ids lib reg .bool :: rules

def reader? : Option Bool :=
  atTypes? (w := sw) (v := tw) ids (.arr root .bool) ["Client", "read"] ["Client", "read"] fun s _ =>
    (translate? ids readerRules Fin.elim0 s).isSome

theorem reader_rejected : reader? = some false := by lem_rfl

theorem unsupported : (check? readerRules "read" (.arr root .bool)).isNone := by lem_rfl

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved
