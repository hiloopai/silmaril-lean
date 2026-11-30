module

public import Silmaril.Servers.Redis.Data.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Legacy

def embedValue : Redis.Value → Data.Value
  | .string bytes => .string bytes
  | .list head tail => .list head tail

def embedStore (store : Redis.Store) : Data.Store :=
  fun key => (store key).map embedValue

def embedCommand : Redis.Command → Data.Command
  | .get key => .get key
  | .set key value => .set key value
  | .del key more => .del key more
  | .lpush key value more => .lpush key value more
  | .lpop key => .lpop key

def embedReply : Redis.Reply → Data.Response
  | .ok => .ok .ok
  | .null => .ok .null
  | .bulk bytes => .ok (.bulk bytes)
  | .integer value => .ok (.integer value)
  | .error .wrongType => .error .wrongType

def embedSchedule (schedule : List (Nat × Redis.Command)) : List (Nat × Data.Command) :=
  schedule.map fun (id, command) => (id, embedCommand command)

def embedObservation (result : Redis.Observation) : Data.Observation :=
  (result.1.map fun op => ⟨op.id, embedCommand op.req, embedReply op.resp⟩, embedStore result.2)

end Silmaril.Servers.Redis.Data.Legacy

end
