module

public import Silmaril.Formats.Email.CAS.Defs

public section

namespace Silmaril.Proofs.Formats.Email.CAS

open Silmaril.Formats.Email.CAS Silmaril.Formats.Email.Schema

variable {Address HeaderAddr RouteAddr Time Body Extra SubmissionId Identity : Type}

theorem mem_rowsFor (resolve : Address → List Identity) (addresses : List Address) (r : Row Address Identity) :
    r ∈ rowsFor resolve addresses ↔ r.address ∈ addresses ∧ Candidate (resolve r.address) r.identity := by
  have hc (ids : List Identity) (x : Option Identity) : x ∈ candidates ids ↔ Candidate ids x := by
    cases ids <;> cases x <;> simp [candidates, Candidate]
  cases r with
  | mk a x => simp [rowsFor, List.mem_flatMap, hc, Row.mk.injEq]

theorem envelope?_eq_some_iff (i : Index HeaderAddr RouteAddr Time Body Extra SubmissionId Identity)
    (key : ContentKey) (tx : SubmissionId) (env : Envelope RouteAddr) :
    i.envelope? key tx = some env ↔
      (∃ payload, i.content.lookup key = some payload) ∧ i.submission tx = some ⟨key, env⟩ := by
  cases h : i.content.lookup key with
  | none => simp [Index.envelope?, h]
  | some payload =>
    cases hs : i.submission tx with
    | none => simp [Index.envelope?, h, hs]
    | some s =>
      cases s with
      | mk k e => by_cases hk : k = key <;> simp [Index.envelope?, h, hs, hk]

end Silmaril.Proofs.Formats.Email.CAS
