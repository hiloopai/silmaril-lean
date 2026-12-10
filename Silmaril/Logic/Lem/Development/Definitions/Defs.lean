module

public import Silmaril.Logic.Lem.Development.Thms
public import Silmaril.Logic.Lem.Directives.Inline.Transfer
public import Silmaril.Logic.Lem.Indreln.Binders.Defs

/-! # Presenting a checked batch by universally quantified defining equations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core

variable {F G : Fragment}

/-- Instantiate the declared scheme at its own parameters. This tests even
phantom arguments and the point of each supplied carrier. -/
def definition (ds : Definitions F G) (s : Scheme) (c : G.Const s) :
    Lem.ToHOL.family.Assertion (F.sum G) :=
  Lem.ToHOL.equation (Indreln.Binders.global (F := F.sum G) (Sum.inr c)) ((ds s c).map Hom.left)

def definitions (ds : Definitions F G) : Contract (F.sum G) :=
  ⟨Set.univ, {p | ∃ s c, definition ds s c = p}⟩

def Contract.define (C : Contract F) (ds : Definitions F G) :=
  C.extend Hom.left (definitions ds)

end Silmaril.Logic.Lem.Development
