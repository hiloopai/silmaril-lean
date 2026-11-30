module

public import Silmaril.Games.LTS.Defs
public import Silmaril.Servers.Redis.Institution.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Game

/-- The opponent chooses an occurrence ID and a command. The response is a Redis reply. -/
abbrev questions : Games.Sig := ⟨Nat × Command, fun _ => Reply⟩

abbrev Move := Games.Move Games.Sig.empty questions

/-- A serial game for a chosen server schedule. An accepted command is pending until its
reply, which also commits the atomic update. -/
inductive Config where
  | ready (store : Store)
  | pending (store : Store) (request : Nat × Command)

inductive Transition : Config → Option Move → Config → Prop where
  | ask (store : Store) (request : Nat × Command) :
      Transition (.ready store) (some (.inr (.ask request))) (.pending store request)
  | answer (store : Store) (request : Nat × Command) :
      Transition (.pending store request) (some (.inr (.ans request (step store request.2).1)))
        (.ready (step store request.2).2)

def lts (initial : Store) : Games.LTS Games.Sig.empty questions :=
  ⟨Config, .ready initial, Transition⟩

/-- A stateful strategy with no lower interface. Plays are serial exchanges in server execution
order. IDs are free game inputs, with freshness imposed when observing a server history. -/
def strategy (initial : Store) : Games.Strategy Games.Sig.empty questions :=
  Games.Strategy.ofLTS (lts initial)

/-- Encode each operation as a question and answer, retaining its occurrence ID. -/
def logPlay (log : List (State.Op Command Reply)) : List Move :=
  log.flatMap fun o => [.inr (.ask (o.id, o.req)), .inr (.ans (o.id, o.req) o.resp)]

/-- Observe the call and reply events of a play at the server interface. -/
def toTrace (play : List Move) : Trace signature :=
  play.map fun
    | .inr (.ask (id, command)) => .recv ⟨id, 0⟩ command
    | .inr (.ans (id, _) reply) => .send ⟨id, 0⟩ reply
    | .inl (.ask impossible) => nomatch impossible
    | .inl (.ans impossible _) => nomatch impossible

end Silmaril.Servers.Redis.Game

end
