module

public import Silmaril.Servers.Redis.ListArgv.Defs
import Silmaril.Proofs.Servers.Redis.ListArgv.Decoder

public section

namespace Silmaril.Servers.Redis.ListArgv

open Data.Lists (Request)

/-- The signed conversion accepts precisely the bounded canonical decimal spellings. -/
theorem signed_iff (word : Bytes) (value : Int) :
    signed? word = some value ↔ Grammar.Signed word value :=
  Proofs.Servers.Redis.ListArgv.signed_iff word value

/-- A successful decode accepts exactly the grammatical argv and returns its typed request. -/
theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.ListArgv.decode_iff argv request

/-- An executed frame has an exact grammatical prefix and follows the typed atomic handler. -/
theorem driveFrame_executed_iff (limits : Data.Limits) (store : Data.Store) (id : Nat)
    (bytes rest : Bytes) (request : Request) (reply : Data.Response) (next : Data.Store) :
    driveFrame limits store id bytes = (.ok (.executed ⟨id, request, reply⟩, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ Parses argv request ∧ bytes = wire ++ rest ∧
        Data.Lists.atomic limits store request reply next :=
  Proofs.Servers.Redis.ListArgv.driveFrame_executed_iff limits store id bytes rest request reply next

/-- A rejected argv consumes its grammatical frame and preserves the store and exact suffix. -/
theorem driveFrame_rejected_iff (limits : Data.Limits) (store : Data.Store) (id : Nat)
    (bytes rest : Bytes) (reason : Error) (next : Data.Store) :
    driveFrame limits store id bytes = (.ok (.rejected reason, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ decode argv = .error reason ∧ bytes = wire ++ rest ∧
        next = store :=
  Proofs.Servers.Redis.ListArgv.driveFrame_rejected_iff limits store id bytes rest reason next

/-- A framing failure preserves the entire input and store. -/
theorem driveFrame_blocked (limits : Data.Limits) (store : Data.Store) (id : Nat)
    {bytes : Bytes} {reason : Resp.FramingError} (h : Wire.readFrame bytes = .error reason) :
    driveFrame limits store id bytes = (.error (reason, bytes), store) := by
  simp [driveFrame, h]

end Silmaril.Servers.Redis.ListArgv
