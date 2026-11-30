module

public import Silmaril.Servers.Redis.Transaction.Defs
public import Silmaril.Servers.Redis.Blocks.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Transaction

open Silmaril.Servers Silmaril.Servers.Redis Silmaril.Servers.Redis.Transaction

private theorem clientDispatch_agrees (store : Store) (state : ClientState) (request : Request) :
    let actual := state.dispatch store request
    let expected := run store (state.executedBlock request)
    (actual.1.commandReplies, actual.2.2) = (expected.1.map State.Op.resp, expected.2) := by
  cases request with
  | multi | discard => cases state <;> rfl
  | exec | command =>
    cases state with
    | idle => rfl
    | multi queue dirty => cases dirty <;> rfl
  | rejected reason =>
    cases reason with
    | unknownCommand => rfl
    | wrongArity name => cases name <;> rfl

theorem dispatch_agrees (server : Server) (client : Nat) (request : Request) :
    let actual := server.dispatch client request
    let expected := run server.store ((server.clients client).executedBlock request)
    (actual.1.commandReplies, actual.2.store) = (expected.1.map State.Op.resp, expected.2) :=
  clientDispatch_agrees server.store (server.clients client) request

theorem run_agrees_blocks (server : Server) (schedule : List ScheduledRequest) :
    let actual := server.run schedule
    let expected := runBlocks server.store (server.executionBlocks schedule)
    (actual.1.flatMap Response.commandReplies, actual.2.store) =
      (expected.1.map State.Op.resp, expected.2) := by
  induction schedule generalizing server with
  | nil => rfl
  | cons input rest ih =>
    obtain ⟨client, request⟩ := input
    have head := dispatch_agrees server client request
    have replies := congrArg Prod.fst head
    have store := congrArg Prod.snd head
    simp only at replies store
    simp only [Server.run, Server.executionBlocks, runBlocks, List.flatMap_cons, List.map_append]
    rw [← store, ← replies]
    exact congrArg (fun (tailReplies, final) =>
      ((server.dispatch client request).1.commandReplies ++ tailReplies, final))
      (ih (server.dispatch client request).2)

end Silmaril.Proofs.Servers.Redis.Transaction
