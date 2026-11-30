module

public import Silmaril.Servers.Redis.LcsArgv.Defs
import Silmaril.Proofs.Servers.Redis.LcsArgv.Decoder

public section

namespace Silmaril.Servers.Redis.LcsArgv

theorem decode_iff (argv : List Bytes) (command : Command) :
    decode argv = some (.ok command) ↔ Parses argv command :=
  Proofs.Servers.Redis.LcsArgv.decode_iff argv command

theorem wrongArity_iff (argv : List Bytes) :
    decode argv = some (.error .wrongArity) ↔
      ∃ word args, argv = word :: args ∧ foldName word = token ∧ args.length < 2 :=
  Proofs.Servers.Redis.LcsArgv.wrongArity_iff argv

/-- The command and both keys count toward the argv bound. -/
theorem argv_length {argv : List Bytes} {request : Command} (h : Parses argv request) :
    3 ≤ argv.length ∧ argv.length ≤ 7 :=
  Proofs.Servers.Redis.LcsArgv.argv_length h

end Silmaril.Servers.Redis.LcsArgv
