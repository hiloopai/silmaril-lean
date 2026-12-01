module

public import Silmaril.Servers.Redis.WireHistory.SortedScores.Defs
public import Silmaril.Servers.Redis.Data.SortedSets.ScoreObservation.Thms
public import Silmaril.Servers.Redis.Data.SortedSets.Thms
import Silmaril.Proofs.Servers.Redis.WireHistory.SortedScores.Bridge
import Silmaril.Servers.Redis.SortedSetArgv.Scores.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Lcs.Thms
import Silmaril.Servers.Redis.Data.ResponseAdapter.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.SortedScores

open Data.Lcs (Config)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : SortedSetArgv.Scores.decode argv = none) :
    decode argv = (Lcs.decode argv).mapError Sum.inl := by
  cases old : Lcs.decode argv <;> simp [decode, routeWith, h, old, Except.map, Except.mapError]

theorem decode_selected {word : Bytes} {name : SortedSetArgv.Scores.Name}
    (token : foldName word = name.token) (args : List Bytes) :
    decode (word :: args) = ((SortedSetArgv.Scores.decodeArgs name args).map ofSortedSet).mapError Sum.inr := by
  simp [decode, routeWith, SortedSetArgv.Scores.decode, (SortedSetArgv.Scores.name_iff ..).mpr token]

theorem inherited_unselected {argv : List Bytes} {request : Request} (h : Lcs.Parses argv request) :
    SortedSetArgv.Scores.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.SortedScores.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.SortedScores.decode_iff argv request

/-- Complete frames preserve the exact suffix on both success and argv rejection. -/
theorem decodeFrame_iff (config : Config) (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame config bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.FrameAt config.val.maxBulkLen frame argv ∧
        bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.SortedScores.decodeFrame_iff config bytes rest result

theorem decodeLog_iff (config : Config) (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Request) :
    decodeLog config client bytes slots = some calls ↔ Decodes config client bytes slots calls :=
  WireHistory.decodeLogWithAt_iff decode_iff client bytes slots calls

theorem response_injective : Function.Injective response :=
  (Data.ResponseAdapter.mapError_injective fun _ _ => Sum.inl.inj).comp
    ((Data.ResponseAdapter.mapError_injective fun _ _ => PackedBitfields.HandlerError.inherited.inj).comp
      (Data.ResponseAdapter.mapError_injective fun _ _ => Arrays.HandlerError.inherited.inj))

/-- The sorted-set route preserves the typed reply and the entire typed next store. -/
theorem sortedSet_step_iff (config : Config) (sparseMaxBytes : Nat) (store next : Data.Store)
    (command : Data.SortedSets.Command) (result : Response) :
    observedStep config sparseMaxBytes store (ofSortedSet command) result next ↔
      ∃ typed, Data.SortedSets.atomic store command typed next ∧ response typed = result :=
  Proofs.Servers.Redis.WireHistory.SortedScores.sortedSet_step_iff config sparseMaxBytes store next command result

theorem wireReplay_iff (config : Config) (sparseMaxBytes : Nat) (initial : Data.Store)
    (clients : List ClientLog) (result : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete config clients result = some history) :
    wireReplay config sparseMaxBytes initial clients result choices outcome ↔
      Data.AdmissibleHistory.replay (atomic config sparseMaxBytes) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWithAt, clean, Lcs.observedStep_eq]

theorem replay_occurrences {config : Config} {sparseMaxBytes : Nat} {initial final : Data.Store}
    {clients : List ClientLog} {result : Nat → Response} {choices : List Nat}
    {log : List (State.Op Request Response)}
    (ran : wireReplay config sparseMaxBytes initial clients result choices (log, final)) :
    (log.map State.Op.id).Perm (clients.flatMap (fun client => client.slots.map Slot.id)) :=
  WireHistory.replayWith_occurrencesAt ran

theorem wireOutcomes_iff (config : Config) (sparseMaxBytes : Nat) (initial : Data.Store)
    (clients : List ClientLog) (result : Nat → Response) (outcome : Outcome Request Response) :
    (∃ choices, wireReplay config sparseMaxBytes initial clients result choices outcome) ↔
      ∃ history, complete config clients result = some history ∧
        Data.AdmissibleHistory.admissible (atomic config sparseMaxBytes) initial history outcome :=
  WireHistory.wireOutcomesWithAt_iff _ _ (Lcs.observedStep_eq config sparseMaxBytes) initial clients result outcome

end Silmaril.Servers.Redis.WireHistory.SortedScores
