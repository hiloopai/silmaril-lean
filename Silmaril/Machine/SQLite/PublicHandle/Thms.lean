module

public import Silmaril.Machine.SQLite.PublicHandle.Defs
public import Silmaril.Machine.SQLite.Handle.Thms
import Silmaril.Proofs.Machine.SQLite.PublicHandle.Laws

public section

namespace Silmaril.Machine.SQLite.PublicHandle

open GlobalState

universe u

variable {Id Owner : Type u} [BEq Id] [Hashable Id] [LawfulBEq Id] [DecidableEq Id]
  {Other : ObjectKind → Type u} {e next : Exposure Id} {kind : Kind}
  {h : Handle.HistoryOf Id Owner Other} {key : Id} {name : PublicId kind}
  {binding : Binding kind}

omit [BEq Id] [Hashable Id] [LawfulBEq Id] [DecidableEq Id] in
theorem lifetime_preserved (extension : e.Extends next)
    (issued : e.lifetime name = some key) : next.lifetime name = some key :=
  Proofs.Machine.SQLite.PublicHandle.lifetime_preserved extension issued

theorem step_extends {actor : Owner} {registry : List Id} {call : Call} {reply : Reply}
    {after : Handle.HistoryOf Id Owner Other} (step : Step actor registry call h e reply after next) :
    e.Extends next :=
  let ⟨_, _, _, _, published⟩ := step
  Proofs.Machine.SQLite.PublicHandle.exposeReply_extends published

omit [DecidableEq Id] in
theorem retired_root (issued : e.lifetime binding.id = some key)
    (freed : h.lookup key = some (.freed kind.objectKind)) :
    observeRoot e h (some binding) = .ok .retired :=
  Proofs.Machine.SQLite.PublicHandle.retired_root issued freed

omit [DecidableEq Id] in
theorem retired_no_input (issued : e.lifetime binding.id = some key)
    (freed : h.lookup key = some (.freed kind.objectKind)) : activeKey e h binding = none :=
  Proofs.Machine.SQLite.PublicHandle.retired_no_input issued freed

omit [DecidableEq Id] in
theorem zombie_no_input {binding : Binding .db} {connection : Handle.Connection Owner}
    (issued : e.lifetime binding.id = some key)
    (zombie : Handle.ConnectionAt h key .zombie connection) : activeKey e h binding = none :=
  Proofs.Machine.SQLite.PublicHandle.zombie_no_input issued zombie

omit [DecidableEq Id] in
theorem borrowed_close {binding : Binding .db} {mode : Handle.CloseMode}
    (borrowed : binding.role = .borrowed) : translate e h (.close mode (some binding)) = none :=
  Proofs.Machine.SQLite.PublicHandle.borrowed_close borrowed

theorem dbAlias_borrowed [DecidableEq Owner] {actor : Owner}
    {statement : Option (Binding .stmt)} {db : Binding .db}
    (result : dbAlias actor h e statement = some (some db)) : db.role = .borrowed :=
  Proofs.Machine.SQLite.PublicHandle.dbAlias_borrowed result

end Silmaril.Machine.SQLite.PublicHandle
