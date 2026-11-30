module

public import Silmaril.Servers.Redis.Data.Legacy.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data

open Silmaril.Servers
open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Data.Legacy

private theorem embedValue_injective : Function.Injective embedValue := by
  intro a b h
  cases a <;> cases b <;> simp_all [embedValue]

theorem embedStore_injective : Function.Injective embedStore := by
  intro a b h
  funext key
  exact Option.map_injective embedValue_injective (congrFun h key)

theorem embedReply_injective : Function.Injective embedReply := by
  intro a b h
  cases a <;> cases b <;> simp_all [embedReply, Int.natCast_inj]

private theorem embed_write (store : Redis.Store) (key : Key) (value : Option Redis.Value) :
    embedStore (store.write key value) = (embedStore store).write key (value.map embedValue) := by
  funext k
  by_cases h : k = key <;> simp [embedStore, Redis.Store.write, Data.Store.write, h]

private theorem embed_isSome (store : Redis.Store) (key : Key) :
    (embedStore store key).isSome = (store key).isSome := by
  cases h : store key <;> simp [embedStore, h]

private theorem embed_deleteFold (keys : List Key) (count : Nat) (store : Redis.Store) :
    keys.foldl (fun (count, current) key =>
      if (current key).isSome then (count + 1, Data.Store.write current key none)
      else (count, current)) (count, embedStore store) =
    let result := keys.foldl (fun (count, current) key =>
      if (current key).isSome then (count + 1, Redis.Store.write current key none)
      else (count, current)) (count, store)
    (result.1, embedStore result.2) := by
  induction keys generalizing count store with
  | nil => rfl
  | cons key rest ih =>
    simp only [List.foldl_cons, embed_isSome]
    split
    · have hw : embedStore (store.write key none) = (embedStore store).write key none :=
        embed_write store key none
      rw [← hw]
      exact ih _ _
    · exact ih _ _

theorem error_preserves_store {limits : Data.Limits} {store next : Data.Store}
    {command : Data.Command} {reason : Data.Error}
    (h : Data.step limits store command = (.error reason, next)) : next = store := by
  cases he : Data.execute limits store command with
  | error why => simpa [Data.step, he] using (congrArg Prod.snd h).symm
  | ok result => obtain ⟨reply, updated⟩ := result; simp [Data.step, he] at h

theorem step_agrees (limits : Data.Limits) (store : Redis.Store) (command : Redis.Command) :
    Data.step limits (embedStore store) (embedCommand command) =
      let result := Redis.step store command
      (embedReply result.1, embedStore result.2) := by
  cases command with
  | get key =>
    cases hk : store key with
    | none => simp [Redis.step, Data.step, Data.execute, embedCommand, embedReply,
        Data.Store.getString, embedStore, hk]
    | some value => cases value <;>
        simp [Redis.step, Data.step, Data.execute, embedCommand, embedReply,
          Data.Store.getString, embedStore, hk, embedValue]
  | set key bytes =>
    simp [Redis.step, Data.step, Data.execute, embedCommand, embedReply, Data.Store.setString,
      embed_write, embedValue]
  | del key more =>
    have hd : Data.deleteKeys (embedStore store) (key :: more) =
        let result := Redis.deleteKeys store (key :: more)
        (result.1, embedStore result.2) := embed_deleteFold (key :: more) 0 store
    simp [Redis.step, Data.step, Data.execute, embedCommand, embedReply, hd]
  | lpush key bytes more =>
    have hk' : embedStore store key = (store key).map embedValue := rfl
    cases hk : store key with
    | none =>
      simp [Redis.step, Data.step, Data.execute, embedCommand, embedReply, hk, hk',
        embed_write, embedValue]
    | some value =>
      cases value with
      | string _ => simp [Redis.step, Data.step, Data.execute, embedCommand, embedReply, hk, hk',
          embedValue]
      | list _ _ => simp [Redis.step, Data.step, Data.execute, embedCommand, embedReply, hk, hk',
          embed_write, embedValue]
  | lpop key =>
    have hk' : embedStore store key = (store key).map embedValue := rfl
    cases hk : store key with
    | none => simp [Redis.step, Data.step, Data.execute, embedCommand, embedReply, hk, hk']
    | some value =>
      cases value with
      | string bytes => simp [Redis.step, Data.step, Data.execute, embedCommand, embedReply, hk, hk',
          embedValue]
      | list head tail => cases tail <;>
          simp [Redis.step, Data.step, Data.execute, embedCommand, embedReply, hk, hk', embed_write,
            embedValue]

theorem run_agrees (limits : Data.Limits) (store : Redis.Store)
    (schedule : List (Nat × Redis.Command)) :
    Data.run limits (embedStore store) (embedSchedule schedule) =
      embedObservation (Redis.run store schedule) := by
  induction schedule generalizing store with
  | nil => rfl
  | cons request rest ih =>
    obtain ⟨id, command⟩ := request
    simp only [embedSchedule, embedObservation] at ih
    simp [Redis.runSchedule, step_agrees, embedSchedule, embedObservation, ih]

end Silmaril.Proofs.Servers.Redis.Data
