module

public import Silmaril.Formats.Email.CAS.Defs
import Silmaril.Proofs.Formats.Email.CAS.Membership

public section

namespace Silmaril.Formats.Email.CAS

open Schema

variable {Address HeaderAddr RouteAddr Time Body Extra SubmissionId Identity Mail : Type}

theorem ContentStore.message?_raw (s : ContentStore Mail) (parseRaw : ByteArray → Option Mail)
    (key : RawCid) : s.message? parseRaw (.raw key) = (s.raw key).bind parseRaw := by
  cases h : s.raw key <;> simp [ContentStore.message?, ContentStore.lookup, h]

theorem ContentStore.message?_parsed (s : ContentStore Mail) (parseRaw : ByteArray → Option Mail)
    (key : ParsedCid) : s.message? parseRaw (.semantic key) = s.parsed key := by
  cases h : s.parsed key <;> simp [ContentStore.message?, ContentStore.lookup, h]

theorem mem_rowsFor (resolve : Address → List Identity) (addresses : List Address) (r : Row Address Identity) :
    r ∈ rowsFor resolve addresses ↔ r.address ∈ addresses ∧ Candidate (resolve r.address) r.identity :=
  Proofs.Formats.Email.CAS.mem_rowsFor resolve addresses r

variable (i : Index HeaderAddr RouteAddr Time Body Extra SubmissionId Identity) (key : ContentKey)

/-- Envelope membership uses the submission with this ID and content key. -/
theorem Index.envelope?_eq_some_iff (tx : SubmissionId) (env : Envelope RouteAddr) :
    i.envelope? key tx = some env ↔
      (∃ payload, i.content.lookup key = some payload) ∧ i.submission tx = some ⟨key, env⟩ :=
  Proofs.Formats.Email.CAS.envelope?_eq_some_iff i key tx env

theorem Index.mem_headerSender (field : SenderField) (r : Row HeaderAddr Identity) :
    r ∈ i.senderRows key (.header field) ↔
      (∃ m, i.message? key = some m ∧ r.address ∈ field.addresses m) ∧
        Candidate (i.headerIds r.address) r.identity := by
  simp only [Index.senderRows, mem_rowsFor, List.mem_flatMap, Option.mem_toList]

theorem Index.mem_headerRecipient (field : RecipientField) (r : Row HeaderAddr Identity) :
    r ∈ i.recipientRows key (.header field) ↔
      (∃ m, i.message? key = some m ∧ r.address ∈ field.addresses m) ∧
        Candidate (i.headerIds r.address) r.identity := by
  simp only [Index.recipientRows, mem_rowsFor, List.mem_flatMap, Option.mem_toList]

/-- A null reverse path contributes zero sender rows. An unresolved non-null
path contributes a sender row with its address and an unknown identity. -/
theorem Index.mem_envelopeSender (tx : SubmissionId) (r : Row RouteAddr Identity) :
    r ∈ i.senderRows key (.envelope tx) ↔
      (∃ env, i.envelope? key tx = some env ∧ env.reversePath = some r.address) ∧
        Candidate (i.routeIds r.address) r.identity := by
  simp only [Index.senderRows, mem_rowsFor, Option.mem_toList, Option.bind_eq_some_iff]

theorem Index.mem_envelopeRecipient (tx : SubmissionId) (r : Row RouteAddr Identity) :
    r ∈ i.recipientRows key (.envelope tx) ↔
      (∃ env, i.envelope? key tx = some env ∧ r.address ∈ env.recipients) ∧
        Candidate (i.routeIds r.address) r.identity := by
  simp only [Index.recipientRows, mem_rowsFor, List.mem_flatMap, Option.mem_toList]

theorem Index.mem_displayRecipients (r : Row HeaderAddr Identity) :
    r ∈ i.displayRecipients key ↔
      r ∈ i.recipientRows key (.header .to) ∨ r ∈ i.recipientRows key (.header .cc) :=
  List.mem_append

/-- Two readable copies with the same To, Cc and header directory yield the
same display list, regardless of Bcc, submissions or the route directory. -/
theorem Index.displayRecipients_eq (j : Index HeaderAddr RouteAddr Time Body Extra SubmissionId Identity)
    (other : ContentKey) {m n : Message HeaderAddr Time Body Extra} (left : i.message? key = some m)
    (right : j.message? other = some n) (directory : i.headerIds = j.headerIds)
    (toEq : RecipientField.to.addresses m = RecipientField.to.addresses n)
    (ccEq : RecipientField.cc.addresses m = RecipientField.cc.addresses n) :
    i.displayRecipients key = j.displayRecipients other := by
  simp [Index.displayRecipients, Index.recipientRows, left, right, directory, toEq, ccEq]

/-- Missing content suppresses rows from every source, including dangling submissions. -/
theorem Index.senderRows_of_missing (missing : i.content.lookup key = none)
    (o : Origin SenderField SubmissionId) : i.senderRows key o = [] := by
  cases o <;> simp [Index.senderRows, Index.message?, ContentStore.message?, Index.envelope?, missing, rowsFor]

theorem Index.recipientRows_of_missing (missing : i.content.lookup key = none)
    (o : Origin RecipientField SubmissionId) : i.recipientRows key o = [] := by
  cases o <;> simp [Index.recipientRows, Index.message?, ContentStore.message?, Index.envelope?, missing, rowsFor]

theorem Index.lookup_of_senderRow {o : Origin SenderField SubmissionId}
    {r : Row (o.Address HeaderAddr RouteAddr) Identity} (member : r ∈ i.senderRows key o) :
    ∃ payload, i.content.lookup key = some payload := by
  cases h : i.content.lookup key with
  | none => simp [i.senderRows_of_missing key h o] at member
  | some payload => exact ⟨payload, rfl⟩

theorem Index.lookup_of_recipientRow {o : Origin RecipientField SubmissionId}
    {r : Row (o.Address HeaderAddr RouteAddr) Identity} (member : r ∈ i.recipientRows key o) :
    ∃ payload, i.content.lookup key = some payload := by
  cases h : i.content.lookup key with
  | none => simp [i.recipientRows_of_missing key h o] at member
  | some payload => exact ⟨payload, rfl⟩

end Silmaril.Formats.Email.CAS
