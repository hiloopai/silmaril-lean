module

public import Silmaril.Servers.Redis.SortedSetArgv.Scores.Defs
import Silmaril.Proofs.Servers.Redis.SortedSetArgv.Scores.Decoder

public section

namespace Silmaril.Servers.Redis.SortedSetArgv.Scores

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token :=
  Proofs.Servers.Redis.SortedSetArgv.Scores.name_iff word name

theorem decode_iff (argv : List Bytes) (request : Data.SortedSets.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.SortedSetArgv.Scores.decode_iff argv request

end Silmaril.Servers.Redis.SortedSetArgv.Scores
