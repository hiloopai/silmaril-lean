module

public import Silmaril.Formats.Sqlite.Vacuum.Rollback.Defs
public import Silmaril.Formats.Sqlite.Vacuum.Undo.Defs
public import Silmaril.Machine.SqliteVfs.Defs

/-! Host assumptions at the activation boundary of the DELETE controller.
The controller sends operation names and receives Boolean acknowledgements.
These observations and byte effects are external to that interface. -/
@[expose] public section
namespace Silmaril.Machine.SQLite.Spec.Vacuum.Activation

open Silmaril.Formats Silmaril.Formats.Sqlite.Vacuum.Rollback

/-- Observations of the same database and sidecar throughout one run.
`held` means exclusive control of those identities. -/
structure Observations (σ : Type) where
  held : σ → Prop
  database : σ → Bytes
  journal : σ → Option Bytes

/-- The scratch backend stages the whole journal with byte zero cleared. -/
def inactive (undo : Bytes) : Bytes := Bytes.ofList (0 :: undo.toList.drop 1)

/-- Restore just the supplied first byte, preserving the other stored bytes. -/
def activateByte (undo stored : Bytes) : Bytes :=
  Bytes.ofList (SqliteVfs.overwrite stored.toList 0 (undo.toList.take 1))

/-- Assumed host effects for the successful prefix. No condition on a
negative reply. In particular, these laws do not relate `source` to `undo`. -/
structure Effects {σ : Type} (v : Observations σ) (perform : Op → StateM σ Bool)
    (source undo : Bytes) : Prop where
  lock : ∀ {a b}, perform .lock a = (true, b) → v.held b
  compare : ∀ {a b}, v.held a → perform .checkSource a = (true, b) → v.database a = source
  preserve : ∀ {op a b}, op ∈ stage.tail ++ [.activate] → v.held a →
    perform op a = (true, b) → v.held b ∧ v.database b = v.database a
  body : ∀ {a b}, v.held a → perform .writeBody a = (true, b) →
    v.journal b = some (inactive undo)
  sync : ∀ {op a b}, op ∈ [Op.syncBody, .syncCreate] → v.held a →
    perform op a = (true, b) → v.journal b = v.journal a
  activate : ∀ {a b}, v.held a → perform .activate a = (true, b) →
    v.journal b = (v.journal a).map (activateByte undo)

end Silmaril.Machine.SQLite.Spec.Vacuum.Activation
