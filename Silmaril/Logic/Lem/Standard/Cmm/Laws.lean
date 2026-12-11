module

public import Silmaril.Logic.Lem.Standard.Cmm.Check

/-! # Laws on all instances of the actual Cmm and Relation exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm
open Core Elaboration Directives.Cmm

variable {w : World} {D : TypeModel}

structure Operations (w : World) (h : Library.Collections.Carriers D) : Prop where
  membership : Library.Collections.Realized .member (Library.Collections.Client.Schemas.member h) w.frame
  union : Library.Collections.Realized .union ((h.executable .hol none .union).get rfl) w.frame
  subset : Library.Collections.Realized .subset h.subset w.frame

abbrev Pred (δ : TyEnv 1) := (δ 0).carrier → Bool
abbrev Edges (δ : TyEnv 1) := (δ 0).carrier × (δ 0).carrier → Bool

variable (c : Certified w) (δ : TyEnv 1) (d : Bool) (e : @Val _ w.types δ eqDict)
  (s : Pred δ) (r : Edges δ)

def Certified.encode (a : Ty 1) := (members c.inputs.sets.realizes δ a).symm

def Certified.applied : Bool :=
  c.names.order.value δ d e (c.encode δ elt s) (c.encode δ pair r)

structure Laws : Prop where
  over : c.names.relOver.value δ d (c.encode δ pair r) (c.encode δ elt s) = true ↔ Over s r
  total : c.names.total.value δ d e (c.encode δ pair r) (c.encode δ elt s) = true ↔ TotalOn s r
  source : c.applied δ d e s r = true ↔ SourceOrder s r

end Silmaril.Logic.Lem.Standard.Cmm
