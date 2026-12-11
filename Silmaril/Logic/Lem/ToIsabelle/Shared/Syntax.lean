module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Slots
public import Silmaril.Logic.Lem.ToHOL.Shared.Defs
public import Silmaril.Logic.Isabelle.Logics.HOL.Thms
public import Silmaril.Logic.Institution.Faithful

/-! # One HOL signature for the equations and goals of a checked build -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared
open Core Lem.ToHOL
open Elaboration (Build)
open Institution.Metatheory.HOL (Seq)

export Lem.ToHOL.Shared (Row Entry claim collect entries Site Goal laws goalSite)
namespace Row
export Lem.ToHOL.Shared.Row (equation goal source refs locals sequent)
end Row
namespace Goal
export Lem.ToHOL.Shared.Goal (ofNamed)
end Goal

variable {t reg w fs} (b : Build t reg w fs)

def Ground := ∀ r ∈ entries b, r.1 = 0

variable {b} (g : Ground b)

def row (i : Site b) : Row b.world.frag 0 := g i.val i.property ▸ i.val.2

def occurrences := Lem.ToHOL.Shared.Batch.occurrences (row g)
def locals := Lem.ToHOL.Shared.Batch.locals (row g)

variable [DecidableEq (Ref b.world.frag 0)]

def layout : Layout 0 := Lem.ToHOL.Shared.Batch.layout (row g)
def binding : Binding b.world.frag (layout g) := Lem.ToHOL.Shared.Batch.binding (row g)
def sequent (i : Site b) : Seq (layout g).sign := Lem.ToHOL.Shared.Batch.sequent (row g) i

noncomputable def judgment (i : Site b) := Isabelle.HOL.translate (sequent g i)

/-- Only defining equations enter the native theory. -/
noncomputable def presentation : Institution.Presentation (Isabelle.rooms.{0} Isabelle.HOL.Native.theory) :=
  ⟨(layout g).sign, judgment g '' laws b⟩

end Silmaril.Logic.Lem.ToIsabelle.Shared
