module

public import Silmaril.Languages.Rust.Grammar.Gat.Defs
import all Silmaril.Languages.Rust.Grammar.Gat.Defs
import Silmaril.Languages.Rust.Grammar.AssociatedItem.Thms

namespace Silmaril.Languages.Rust.Grammar

private theorem bind_ok {α β : Type} {x : Except Diagnostic α} {f : α → Except Diagnostic β} {b : β} :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Except.bind]

private theorem require_ok {α : Type} {eof ts what} {x : Option α} {a : α} :
    requireGat eof ts what x = .ok a ↔ x = some a := by
  cases x <;> simp [requireGat]

private theorem bounds_iff {eof ts bounds rest} :
    parseGatBounds eof ts = .ok (bounds, rest) ↔
      (match bounds with
       | none => gatColon ts = false ∧ rest = ts
       | some b => gatColon ts = true ∧ parseTypeBoundsPrefix eof gatBoundsEnd ts = .ok (b, rest)) := by
  cases hc : gatColon ts <;> cases bounds <;> simp [parseGatBounds, hc, eq_comm]
  all_goals cases parseTypeBoundsPrefix eof gatBoundsEnd ts <;> simp [Except.map, Prod.ext_iff]

private theorem tail_iff {eof mode ts rest} {tail : GatTail mode} :
    parseGatTail eof mode ts = .ok (tail, rest) ↔ GatTailPrefix eof ts tail rest := by
  cases tail <;>
    simp only [parseGatTail, GatTailPrefix, bind, bind_ok, Prod.exists, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, GatTail.required.injEq, GatTail.assigned.injEq, require_ok]
  · grind [bounds_iff]
  · grind

public theorem Proofs.parseGatMemberPrefix_iff {mode eof attrs ts rest} {value : Decorated (GatMember mode)} :
    parseGatMemberPrefix mode eof attrs ts = .ok (value, rest) ↔ GatMemberPrefix mode eof attrs ts value rest := by
  rcases value with ⟨dec, value⟩
  cases hv : parseVisibilityPrefix ts with
  | error => cases value <;> simp [parseGatMemberPrefix, GatMemberPrefix, hv, bind, Except.bind]
  | ok pair =>
    rcases pair with ⟨vis, head⟩
    cases hh : gatHead head with
    | none =>
      cases value <;>
        simp [parseGatMemberPrefix, GatMemberPrefix, hv, hh, bind, bind_ok, pure, Except.pure,
          Prod.exists, ← parseAssociatedMemberPrefix_iff]
      constructor
      · rintro ⟨⟨_, _⟩, h, rfl, rfl⟩
        exact ⟨⟨vis, head, ⟨rfl, rfl⟩, hh⟩, h⟩
      · rintro ⟨_, h⟩
        exact ⟨⟨_, _⟩, h, rfl, rfl⟩
    | some pair =>
      rcases pair with ⟨kw, tail⟩
      cases vis <;> cases value <;>
        simp [parseGatMemberPrefix, GatMemberPrefix, hv, hh, bind, bind_ok, pure, Except.pure,
          Prod.exists, require_ok, tail_iff]
      rename_i item
      constructor
      · rintro ⟨name, afterName, hi, _, afterParams, hp, params, rfl, ending, ht, rfl, rfl⟩
        exact ⟨rfl, tail, ⟨rfl, rfl⟩, afterName, hi, afterParams, hp, ht⟩
      · rintro ⟨rfl, _, ⟨rfl, rfl⟩, afterName, hi, afterParams, hp, ht⟩
        cases item
        exact ⟨_, afterName, hi, _, afterParams, hp, _, rfl, _, ht, rfl, rfl⟩

public theorem Proofs.parseGatBodyPrefix_iff {mode eof ts rest} {body : GatBody mode} :
    parseGatBodyPrefix mode eof ts = .ok (body, rest) ↔ GatBodyPrefix mode ts body rest := by
  constructor
  · intro h
    simp only [parseGatBodyPrefix, bind, Except.bind, pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i op cl children suffix
    cases he : ItemSequence.parseAssociated cl.startByte children (parseGatMemberPrefix mode cl.startByte) with
    | error => simp [he] at h
    | ok r =>
      rcases r with ⟨attrs, members⟩
      simp [he] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .brace ((parseAssociated_entries_iff Proofs.parseGatMemberPrefix_iff).mp he)
  · rintro ⟨h⟩
    simp [parseGatBodyPrefix, (parseAssociated_entries_iff Proofs.parseGatMemberPrefix_iff).mpr h,
      bind, Except.bind, pure, Except.pure]

end Silmaril.Languages.Rust.Grammar
