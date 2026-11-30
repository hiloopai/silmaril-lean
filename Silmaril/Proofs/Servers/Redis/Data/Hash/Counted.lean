module

public import Silmaril.Servers.Redis.Data.Hash.Counted.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Hash.Counted

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data hiding execute
open Silmaril.Servers.Redis.Data.Hash.Counted

private theorem lookup_agrees (store : Store) (key : Key) :
    lookup store key = (Hash.lookup store key).map Hash.entries := by
  unfold lookup Hash.lookup
  cases store key with
  | none => rfl
  | some value => cases value <;> rfl

theorem execute_hgetex_agrees (store : Store) (key : Key) (first : Bytes) (more : List Bytes) :
    (execute store (.hgetex key first more)).map (fun (reply, next) => (Hash.ReplySpec.exact reply, next)) =
      Hash.execute store (.hmget key first more) := by
  simp only [execute, lookup_agrees, Hash.execute, Hash.readHash]
  cases Hash.lookup store key <;> rfl

theorem execute_hgetdel_store (store : Store) (key : Key) (first : Bytes) (more : List Bytes) :
    (execute store (.hgetdel key first more)).map Prod.snd =
      (Hash.execute store (.hdel key first more)).map Prod.snd := by
  simp only [execute, lookup_agrees, Hash.execute]
  cases Hash.lookup store key <;> rfl

theorem execute_hsetex_commit (store : Store) (key : Key) (first : Hash.Field) (more : List Hash.Field)
    (condition : Condition) (keepTTL : Bool) (entries : List Hash.Field)
    (found : lookup store key = .ok entries) (allowed : condition.allows entries (first :: more) = true) :
    (execute store (.hsetex key condition keepTTL first more)) =
      (Hash.execute store (.hmset key first more)).map (fun (_, next) => (.integer 1, next)) := by
  simp [execute, found, bind, Except.bind, allowed]

theorem execute_hsetex_unconditional (store : Store) (key : Key)
    (first : Hash.Field) (more : List Hash.Field) (keepTTL : Bool) :
    execute store (.hsetex key .unconditional keepTTL first more) =
      (Hash.execute store (.hmset key first more)).map (fun (_, next) => (.integer 1, next)) := by
  simp only [execute, lookup_agrees, Hash.execute]
  cases Hash.lookup store key <;> rfl

end Silmaril.Proofs.Servers.Redis.Data.Hash.Counted
