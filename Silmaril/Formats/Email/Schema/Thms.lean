module

public import Silmaril.Formats.Email.Schema.Store
import Silmaril.Proofs.Formats.Email.Schema.Store

public section

namespace Silmaril.Formats.Email.Schema

variable {Address Time Body Extra Identity MailboxName MessageKey Content Flags : Type}

@[simp] theorem MessageCore.core_toMessage (c : MessageCore Address Time Body) :
    (c.toMessage (Extra := Extra)).core = c := rfl

theorem MessageCore.toMessage_inj {c d : MessageCore Address Time Body} :
    c.toMessage (Extra := Extra) = d.toMessage ↔ c = d :=
  ⟨congrArg Message.core, congrArg MessageCore.toMessage⟩

@[simp] theorem Mailbox.lookup_stale (box : Mailbox MessageKey Flags) {epoch : MailboxNumber}
    (h : epoch ≠ box.epoch) (uid : MailboxNumber) : box.lookup epoch uid = none := by
  simp [Mailbox.lookup, h]

/-- One flag write changes exactly the matching existing placement. An absent
placement, an old epoch or a different UID keeps its previous observation. -/
theorem Mailbox.lookup_setFlags (box : Mailbox MessageKey Flags) (epoch uid e u : MailboxNumber)
    (flags : Flags) :
    (box.setFlags epoch uid flags).lookup e u =
      if e = epoch ∧ u = uid then (box.lookup e u).map (fun p => { p with flags })
      else box.lookup e u :=
  Proofs.Formats.Email.Schema.lookup_setFlags box epoch uid e u flags

theorem Store.placement?_setFlags [DecidableEq Identity] [DecidableEq MailboxName]
    (s : Store Identity MailboxName MessageKey Content Flags)
    (loc q : Location Identity MailboxName) (flags : Flags) :
    (s.setFlags loc flags).placement? q =
      if q = loc then (s.placement? q).map (fun p => { p with flags }) else s.placement? q :=
  Proofs.Formats.Email.Schema.placement?_setFlags s loc q flags

@[simp] theorem Store.messages_setFlags [DecidableEq Identity] [DecidableEq MailboxName]
    (s : Store Identity MailboxName MessageKey Content Flags)
    (loc : Location Identity MailboxName) (flags : Flags) :
    (s.setFlags loc flags).messages = s.messages := rfl

@[simp] theorem Store.contentAt?_setFlags [DecidableEq Identity] [DecidableEq MailboxName]
    (s : Store Identity MailboxName MessageKey Content Flags)
    (loc q : Location Identity MailboxName) (flags : Flags) :
    (s.setFlags loc flags).contentAt? q = s.contentAt? q := by
  by_cases h : q = loc <;>
    simp [Store.contentAt?, Store.placement?_setFlags, h, Option.bind_map,
      Function.comp_def]

/-- Every resolved placement in a self-contained store can retrieve content. -/
theorem Store.contentAt?_of_resolved {s : Store Identity MailboxName MessageKey Content Flags}
    (complete : s.Resolved) {loc p} (h : s.placement? loc = some p) :
    ∃ content, s.contentAt? loc = some content := by
  simpa [Store.contentAt?, h] using complete loc p h

/-- Marking messages leaves the entire POP snapshot, including numbering, intact. -/
@[simp] theorem Account.maildrop_setFlags [DecidableEq MailboxName]
    (a : Account MailboxName MessageKey Flags) (id : MailboxId MailboxName)
    (epoch uid : MailboxNumber) (flags : Flags) :
    (a.setFlags id epoch uid flags).maildrop = a.maildrop := by
  cases id <;> by_cases he : epoch = a.inbox.epoch <;>
    simp [Account.setFlags, Account.maildrop, Mailbox.setFlags, he, List.map_map,
      Function.comp_def, Placement.setFlagsAt]

/-- The nth inbox entry supplies POP message number n+1, including gaps in the UID space. -/
theorem Account.messageAt?_maildrop (a : Account MailboxName MessageKey Flags) (n : Nat) :
    a.maildrop.messageAt? (n + 1) = a.inbox.entries[n]?.map Placement.message := by
  simp [Account.maildrop, Maildrop.messageAt?]

end Silmaril.Formats.Email.Schema
