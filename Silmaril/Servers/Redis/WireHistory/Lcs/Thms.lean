module

public import Silmaril.Servers.Redis.WireHistory.Lcs.Defs
import Silmaril.Proofs.Servers.Redis.WireHistory.Lcs.Bridge
import Silmaril.Proofs.Servers.Redis.WireHistory.Lcs.Precedence
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.HyperLogLog.Thms
import Silmaril.Servers.Redis.Data.ResponseAdapter.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.Lcs

open Data.Lcs (Config)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : LcsArgv.decode argv = none) :
    decode argv = ((HyperLogLog.decode argv).map Sum.inl).mapError Sum.inl := by
  simp [decode, routeWith, h]

theorem decode_selected {word : Bytes} (name : foldName word = LcsArgv.token) (args : List Bytes) :
    decode (word :: args) = ((LcsArgv.decodeArgs args).map Sum.inr).mapError Sum.inr := by
  simp [decode, routeWith, LcsArgv.decode, name]

theorem inherited_unselected {argv : List Bytes} {request : HyperLogLog.Request}
    (h : HyperLogLog.Parses argv request) : LcsArgv.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.Lcs.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.Lcs.decode_iff argv request

/-- Request framing uses the configured bulk limit and preserves the suffix
on both admission and argv rejection. -/
theorem decodeFrame_iff (config : Config) (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame config bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.FrameAt config.val.maxBulkLen frame argv ∧
        bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.Lcs.decodeFrame_iff config bytes rest result

theorem decodeLog_iff (config : Config) (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Request) :
    decodeLog config client bytes slots = some calls ↔ Decodes config client bytes slots calls :=
  WireHistory.decodeLogWithAt_iff decode_iff client bytes slots calls

theorem reply_injective : Function.Injective reply :=
  Proofs.Servers.Redis.WireHistory.Lcs.reply_injective

theorem response_injective : Function.Injective response :=
  Proofs.Servers.Redis.WireHistory.Lcs.response_injective

theorem observedStep_eq (config : Config) (sparseMaxBytes : Nat) :
    observedStep config sparseMaxBytes = atomic config sparseMaxBytes := by
  simp [observedStep, atomic, HyperLogLog.observedStep_eq]

theorem inherited_step_iff (config : Config) (sparseMaxBytes : Nat) (store next : Data.Store)
    (request : HyperLogLog.Request) (result : HyperLogLog.Response) :
    observedStep config sparseMaxBytes store (.inl request) (result.mapError Sum.inl) next ↔
      HyperLogLog.observedStep config.val sparseMaxBytes store request result next :=
  Data.ResponseAdapter.atomic_iff (fun _ _ => Sum.inl.inj) _ _ _ _ _

theorem lcs_response_iff (config : Config) (sparseMaxBytes : Nat) (store next : Data.Store)
    (request : Data.Lcs.Command) (result : Response) :
    observedStep config sparseMaxBytes store (.inr request) result next ↔
      lcsStep config store request = (result, next) :=
  Iff.rfl

theorem lcs_step_iff (config : Config) (sparseMaxBytes : Nat) (store next : Data.Store)
    (request : Data.Lcs.Command) (result : Data.Lcs.Response) :
    observedStep config sparseMaxBytes store (.inr request) (response result) next ↔
      Data.Lcs.atomic config store request result next := by
  change (response (Data.Lcs.reply config store request), store) = (response result, next) ↔
    (Data.Lcs.reply config store request, store) = (result, next)
  simp [response_injective.eq_iff]

/-- Key lookup supplies the first handler error even with an invalid operand
or an over-limit workspace. -/
theorem wrong_type_first (config : Config) (store : Data.Store) (left right : Key)
    (minimum : Option Int)
    (bad : Data.Lcs.readInput store left = .error .nonStringKey ∨
      Data.Lcs.readInput store right = .error .nonStringKey) :
    Data.Lcs.prepare config store left right minimum = .error .nonStringKey :=
  Proofs.Servers.Redis.WireHistory.Lcs.wrong_type_first config store left right minimum bad

theorem invalid_minimum_before_workspace (config : Config) (store : Data.Store)
    (left right : Key) (a b operand : Bytes) {error : Data.Error}
    (readLeft : Data.Lcs.readInput store left = .ok a) (readRight : Data.Lcs.readInput store right = .ok b)
    (invalid : Data.Strings.parseInt64 operand = .error error) :
    Data.Lcs.prepare config store left right (some (LcsArgv.minimum operand)) = .error .invalidMinMatchLen :=
  Proofs.Servers.Redis.WireHistory.Lcs.invalid_minimum_before_workspace config store left right a b operand
    readLeft readRight invalid

theorem frame_step_iff (config : Config) (sparseMaxBytes : Nat) (store next : Data.Store)
    (bytes rest : Bytes) (request : Request) (result : Response) :
    (decodeFrame config bytes = .ok (.ok request, rest) ∧ observedStep config sparseMaxBytes store request result next) ↔
      (∃ frame argv, Wire.FrameAt config.val.maxBulkLen frame argv ∧ bytes = frame ++ rest ∧ Parses argv request) ∧
        atomic config sparseMaxBytes store request result next := by
  simp [decodeFrame_iff, decode_iff, observedStep_eq]

theorem wireReplay_iff (config : Config) (sparseMaxBytes : Nat) (initial : Data.Store) (clients : List ClientLog)
    (result : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete config clients result = some history) :
    wireReplay config sparseMaxBytes initial clients result choices outcome ↔
      Data.AdmissibleHistory.replay (atomic config sparseMaxBytes) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWithAt, clean, observedStep_eq]

theorem replay_occurrences {config : Config} {sparseMaxBytes : Nat} {initial final : Data.Store}
    {clients : List ClientLog} {result : Nat → Response} {choices : List Nat} {log : List (State.Op Request Response)}
    (ran : wireReplay config sparseMaxBytes initial clients result choices (log, final)) :
    (log.map State.Op.id).Perm (clients.flatMap (fun client => client.slots.map Slot.id)) :=
  WireHistory.replayWith_occurrencesAt ran

theorem wireOutcomes_iff (config : Config) (sparseMaxBytes : Nat) (initial : Data.Store) (clients : List ClientLog)
    (result : Nat → Response) (outcome : Outcome Request Response) :
    (∃ choices, wireReplay config sparseMaxBytes initial clients result choices outcome) ↔
      ∃ history, complete config clients result = some history ∧
        Data.AdmissibleHistory.admissible (atomic config sparseMaxBytes) initial history outcome :=
  WireHistory.wireOutcomesWithAt_iff _ _ (observedStep_eq config sparseMaxBytes) initial clients result outcome

end Silmaril.Servers.Redis.WireHistory.Lcs
