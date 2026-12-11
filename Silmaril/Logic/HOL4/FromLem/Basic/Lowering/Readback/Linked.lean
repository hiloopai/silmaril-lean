module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Thms
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Thms
public import Silmaril.Logic.HOL4.Syntax.Compare

@[expose] public section

/-! # Locating the native client terms in a larger Standard development -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback

open Lem
open Lem.Standard.VerifiedTargets.Emitted (Fields)

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)
  {O : TypeOps} (L : Library O)

abbrev Wrapper := Comparator.Checked d Source.functionType Source.functionKey Client.route.target false

def wrapper? : Option (Wrapper d) :=
  Comparator.check d Source.functionType Source.functionKey Client.route.target false false

/-- The two product instances and the wrapper instance needed by this client. -/
def theory : Set (kernelRoom O).Sen :=
  {(Product.equations L (.arr .bool .bool) .bool).lower,
   (Product.equations L .bool .bool).lower,
   ((Source.functionDecl L).equation Client.bools).lower}

def native (call v : Bool) : Sentence (Source.functionDecl L).target :=
  if call then Client.native L v else (observe L v).map (Source.functionDecl L).inclusion

variable {d} (u : Wrapper d)

/-- Retain the claim actually linked and the native term actually decoded. -/
structure Observation (call v : Bool) (xs : Fields) where
  source : Shallow.NamedClaim d.development (claimKey call v)
  read : ReadClaim Client.plan L (Source.functionDecl L).target source
    (instances d.development.world u.exported.symbol u.eq) xs
  shape : read.native = native L call v

/-- No source meaning or quantifier is evaluated. The final comparison
selects one of the native results proved for these clients. -/
def observation? (call v : Bool) (xs : Fields) : Option (Observation L u call v xs) := do
  let some c := (d.development.claim? (claimKey call v)).attach | none
  let q : Shallow.NamedClaim d.development (claimKey call v) := ⟨c.val, c.property⟩
  let some r := readClaim Client.plan L (Source.functionDecl L).target q (instances d.development.world u.exported.symbol u.eq) xs | none
  if h : r.native = native L call v then some ⟨q, r, h⟩ else none

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback
