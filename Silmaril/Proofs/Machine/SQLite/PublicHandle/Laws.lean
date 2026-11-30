module

public import Silmaril.Machine.SQLite.PublicHandle.Defs
public import Silmaril.Machine.SQLite.GlobalState.Store.Thms
import all Silmaril.Machine.SQLite.PublicHandle.Defs
public import Silmaril.Machine.SQLite.Handle.Thms
import Std.Data.ExtHashMap.Lemmas

public section

namespace Silmaril.Proofs.Machine.SQLite.PublicHandle

open Silmaril.Machine.SQLite Silmaril.Machine.SQLite.GlobalState
open Silmaril.Machine.SQLite.PublicHandle

universe u

variable {Id Owner : Type u} [BEq Id] [Hashable Id] [LawfulBEq Id] [DecidableEq Id]
  {Other : ObjectKind → Type u} {e next : Exposure Id} {kind : Kind}
  {h : Handle.HistoryOf Id Owner Other} {key : Id} {name : PublicId kind}
  {binding : Binding kind}

omit [BEq Id] [Hashable Id] [LawfulBEq Id] [DecidableEq Id] in
theorem lifetime_preserved (extendsHistory : e.Extends next)
    (issued : e.lifetime name = some key) : next.lifetime name = some key := by
  obtain ⟨added, extension⟩ := extendsHistory
  unfold Exposure.lifetime at issued ⊢
  cases lookup : e.issued[name.index]? with
  | none => simp [lookup] at issued
  | some entry =>
    have inRange := List.getElem?_eq_some_iff.mp lookup
    rw [extension, List.getElem?_append_left inRange.choose, lookup]
    simpa only [lookup] using issued

omit [BEq Id] [Hashable Id] [LawfulBEq Id] in
theorem exposeReply_extends {call : Call} {coreReply : Handle.Reply Id} {reply : Reply}
    (published : exposeReply e call coreReply = some (reply, next)) : e.Extends next := by
  have unchanged : e.Extends e := ⟨[], (List.append_nil _).symm⟩
  have issue {kind : Kind} {key : Id} {binding : Binding kind} {next : Exposure Id}
      (result : e.issue kind key = some (binding, next)) : e.Extends next := by
    unfold Exposure.issue at result
    split at result
    · contradiction
    · cases result
      exact ⟨_, rfl⟩
  have optional {kind : Kind} {key : Option Id} {binding : Option (Binding kind)}
      {next : Exposure Id} (result : publish e kind key = some (binding, next)) :
      e.Extends next := by
    cases key with
    | none =>
      cases result
      exact unchanged
    | some key =>
      cases eq : e.issue kind key with
      | none => simp [publish, eq] at result
      | some value =>
        rcases value with ⟨owned, updated⟩
        simp [publish, eq] at result
        exact result.2 ▸ issue eq
  have unmap {α : Type} {source : Option (α × Exposure Id)} {wrap : α → Reply}
      (eq : source.map (fun (value, ledger) => (wrap value, ledger)) = some (reply, next)) :
      ∃ value, source = some (value, next) := by
    cases source with
    | none => contradiction
    | some value =>
      rcases value with ⟨returned, ledger⟩
      cases eq
      exact ⟨returned, rfl⟩
  cases call <;> cases coreReply <;> simp only [exposeReply] at published <;> try contradiction
  · obtain ⟨_, eq⟩ := unmap published
    exact optional eq
  · obtain ⟨_, eq⟩ := unmap published
    exact optional eq
  · obtain ⟨_, eq⟩ := unmap published
    exact issue eq
  · obtain ⟨_, eq⟩ := unmap published
    exact issue eq
  · cases published
    exact unchanged
  · cases published
    exact unchanged

omit [DecidableEq Id] in
theorem retired_root (issued : e.lifetime binding.id = some key)
    (freed : h.lookup key = some (.freed kind.objectKind)) :
    observeRoot e h (some binding) = .ok .retired := by
  simp [observeRoot, issued, freed, Pure.pure, Except.pure]

omit [DecidableEq Id] in
theorem retired_no_input (issued : e.lifetime binding.id = some key)
    (freed : h.lookup key = some (.freed kind.objectKind)) :
    activeKey e h binding = none := by
  simp [activeKey, issued, freed]

omit [DecidableEq Id] in
theorem zombie_no_input {binding : Binding .db} {connection : Handle.Connection Owner}
    (issued : e.lifetime binding.id = some key)
    (zombie : Handle.ConnectionAt h key .zombie connection) :
    activeKey e h binding = none := by
  simp [Handle.ConnectionAt] at zombie
  simp [activeKey, issued, zombie]

omit [DecidableEq Id] in
theorem borrowed_close {binding : Binding .db} {mode : Handle.CloseMode}
    (borrowed : binding.role = .borrowed) :
    translate e h (.close mode (some binding)) = none := by
  simp [translate, Option.mapM, ownedKey, borrowed]

theorem dbAlias_borrowed [DecidableEq Owner] {actor : Owner}
    {statement : Option (Binding .stmt)} {db : Binding .db}
    (result : dbAlias actor h e statement = some (some db)) : db.role = .borrowed := by
  cases statement with
  | none => cases result
  | some statement =>
    simp only [dbAlias] at result
    split at result <;> try contradiction
    split at result <;> try contradiction
    split at result <;> try contradiction
    split at result <;> try contradiction
    split at result <;> try contradiction
    cases result
    rfl

end Silmaril.Proofs.Machine.SQLite.PublicHandle
