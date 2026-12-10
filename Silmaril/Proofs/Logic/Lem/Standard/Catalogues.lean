module

public import Silmaril.Logic.Lem.Standard.Dispatch

/-! # External specifications and sites never justify a value binding -/

namespace Silmaril.Logic.Lem.Standard.Proofs
open Elaboration
variable {t : Surface.Target} (p : Prepared t)

private theorem noValue {w s l b pub v}
    (h : p.catalogues.declaration w s ⟨l, .value b⟩ pub v) : False := by
  rcases h with ((sites | basic | structural) | word) | coll
  · cases sites.1
  · cases basic.2 <;> cases ‹Library.Basic.Specifies ..›
  · cases structural.1
  · cases word with
    | symbol src => cases src
    | site found => simp [Library.Word.site?] at found
  · cases coll with | op _ _ _ _ _ _ src => cases src

public theorem external_iff (w s d pub v) :
    p.externalRules.declaration w s d pub v ↔ p.catalogues.declaration w s d pub v := by
  cases d with | mk l node =>
    cases node <;> try rfl
    exact ⟨False.elim, noValue p⟩

public theorem catalogues_included : p.catalogues.Included p.externalRules := by
  refine ⟨rfl, ?_, fun w s d pub v => (external_iff p w s d pub v).mpr, ?_⟩ <;>
    intros <;> rcases ‹_ ∨ _› with ((no | no | no) | no) | no <;> contradiction

end Silmaril.Logic.Lem.Standard.Proofs
