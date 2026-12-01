module

public import Silmaril.Formats.Email.Schema.Store

public section

namespace Silmaril.Proofs.Formats.Email.Schema

open Silmaril.Formats.Email.Schema

variable {Identity MailboxName MessageKey Content Flags : Type}

theorem lookup_setFlags (box : Mailbox MessageKey Flags) (epoch uid e u : MailboxNumber)
    (flags : Flags) :
    (box.setFlags epoch uid flags).lookup e u =
      if e = epoch ∧ u = uid then (box.lookup e u).map (fun p => { p with flags })
      else box.lookup e u := by
  by_cases he : epoch = box.epoch <;> by_cases hq : e = box.epoch
  · subst epoch; subst e
    simp [Mailbox.setFlags, Mailbox.lookup]
    change (box.entries.find? (fun p => p.uid == u)).map (fun p => p.setFlagsAt uid flags) = _
    cases h : box.entries.find? (fun p => p.uid == u) with
    | none => simp
    | some p =>
      have hu : p.uid = u :=
        eq_of_beq (List.find?_some (p := fun (row : Placement MessageKey Flags) => row.uid == u) h)
      subst u
      by_cases hit : p.uid = uid <;> simp [Placement.setFlagsAt, hit]
  · subst epoch; simp [Mailbox.setFlags, Mailbox.lookup, hq]
  · subst e; simp [Mailbox.setFlags, he, Ne.symm he]
  · simp [Mailbox.setFlags, Mailbox.lookup, he, hq]

theorem mailbox?_setFlags [DecidableEq MailboxName] (a : Account MailboxName MessageKey Flags)
    (id other : MailboxId MailboxName) (epoch uid : MailboxNumber) (flags : Flags) :
    (a.setFlags id epoch uid flags).mailbox? other =
      if other = id then (a.mailbox? other).map (fun box => box.setFlags epoch uid flags)
      else a.mailbox? other := by
  cases id <;> cases other <;> simp [Account.setFlags, Account.mailbox?]

theorem placement?_setFlags [DecidableEq Identity] [DecidableEq MailboxName]
    (s : Store Identity MailboxName MessageKey Content Flags)
    (loc q : Location Identity MailboxName) (flags : Flags) :
    (s.setFlags loc flags).placement? q =
      if q = loc then (s.placement? q).map (fun p => { p with flags }) else s.placement? q := by
  rcases loc with ⟨a, b, e, u⟩
  rcases q with ⟨aq, bq, eq, uq⟩
  by_cases ha : aq = a
  · subst aq
    by_cases hb : bq = b
    · subst bq
      by_cases hit : eq = e ∧ uq = u <;>
        simp [Store.placement?, Store.setFlags, mailbox?_setFlags, lookup_setFlags,
          hit, Option.map_bind, Option.bind_map, Function.comp_def]
    · simp [Store.placement?, Store.setFlags, mailbox?_setFlags, hb, Option.bind_map, Function.comp_def]
  · simp [Store.placement?, Store.setFlags, ha]

end Silmaril.Proofs.Formats.Email.Schema
