module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.CacheLookup

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup

theorem honsAssocEqual_equation (key cache : Object) :
    honsAssocEqual key cache =
      eval Source.honsAssocEqualFormals Source.honsAssocEqual (by decide) ![key, cache] := by
  change honsAssocEqual key cache =
    (if ofBool (!cache.consp) = nil then
      if (if ofBool cache.car.consp = nil then nil else key.equal cache.car.car) = nil then
        honsAssocEqual key cache.cdr else cache.car
      else nil)
  cases cache <;> try rfl
  rename_i entry tail
  change (if entry.consp && decide (key = entry.car) then entry else honsAssocEqual key tail) =
    (if (if ofBool entry.consp = nil then nil else key.equal entry.car) = nil then
      honsAssocEqual key tail else entry)
  cases h : entry.consp <;> by_cases he : key = entry.car <;> simp_all [equal, ofBool]

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.CacheLookup
