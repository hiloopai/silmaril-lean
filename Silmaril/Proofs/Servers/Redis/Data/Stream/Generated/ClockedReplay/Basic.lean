module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.Basic

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.Generated
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay

attribute [local instance] lexOrd

private theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

private theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

/-- `autoID` agrees with `candidate … .auto`, which always succeeds. -/
theorem autoID_eq_candidate (now : UInt64) (last : ID) :
    candidate now last .auto = some (autoID now last) := by
  rfl

/-- `autoID` always produces an ID strictly above `last`, whatever `now` reads. -/
theorem autoID_advance (now : UInt64) {last : ID} (h : last ≠ ID.max) :
    compare last (autoID now last) = .lt := by
  unfold autoID
  split
  · exact (Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.compare_lt_iff _ _).mpr
      (.inl ‹_›)
  · exact Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.succ_advance h

/-- The derived auto ID is never `0-0`. -/
theorem autoID_nonzero (now : UInt64) {last : ID} (h : last ≠ ID.max) :
    autoID now last ≠ ID.min := by
  intro hmz
  have adv := autoID_advance now h
  rw [hmz] at adv
  exact absurd ((Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.compare_lt_iff
    last ID.min).mp adv) (by simp [ID.min, UInt64.lt_iff_toNat_lt])

/-- When the clock contributes (`last.ms < now`), the derived ID is `(now, 0)`. -/
theorem autoID_clock (now : UInt64) (last : ID) (h : clockContributes now last) :
    autoID now last = ⟨now, 0⟩ := by
  unfold autoID clockContributes at *; simp [h]

/-- When the clock does not contribute (`now ≤ last.ms`), the derived ID is `ID.succ last`. -/
theorem autoID_succ (now : UInt64) (last : ID) (h : ¬clockContributes now last) :
    autoID now last = ID.succ last := by
  unfold autoID clockContributes at *; simp [h]

/-- `autoStep` equals the generated step at the same time, key and arguments. -/
theorem autoStep_eq (now : UInt64) (store : Store) (key : Key) (fieldValue : Bytes × Bytes)
    (more : List (Bytes × Bytes)) (noMkstream : Bool) :
    autoStep now store key fieldValue more noMkstream =
      Generated.step now store (.xadd key .auto fieldValue more noMkstream) := by
  rfl

/-- Two different command-time snapshots produce the same step result when neither
contributes (both are behind or equal to `last.ms`): the successor rule dominates. -/
theorem auto_time_insensitive_behind {now₁ now₂ : UInt64} {store : Store} {key : Key}
    {fieldValue : Bytes × Bytes} {more : List (Bytes × Bytes)} {noMkstream : Bool}
    (h₁ : ¬clockContributes now₁ (lastGenerated store key))
    (h₂ : ¬clockContributes now₂ (lastGenerated store key)) :
    autoStep now₁ store key fieldValue more noMkstream =
      autoStep now₂ store key fieldValue more noMkstream := by
  unfold clockContributes at h₁ h₂
  -- Suffices to show execute gives the same result
  suffices he : Generated.execute now₁ store (.xadd key .auto fieldValue more noMkstream) =
      Generated.execute now₂ store (.xadd key .auto fieldValue more noMkstream) by
    simp only [autoStep, Generated.step, he]
  -- Case-split on the key lookup to resolve getStream and relate lastGenerated
  simp only [Generated.execute, getStream]
  cases hk : store key with
  | none =>
    -- Missing key: getStream = .ok none, lastGenerated = ID.min
    simp only [lastGenerated, hk] at h₁ h₂
    simp only [hk, ok_bind, candidate, Value.empty, Option.getD_none, h₁, h₂, ite_false]
  | some val =>
    cases val with
    | stream value =>
      -- Existing stream: getStream = .ok (some value)
      simp only [lastGenerated, hk] at h₁ h₂
      simp only [hk, ok_bind, candidate, Option.getD_some, h₁, h₂, ite_false]
    | _ =>
      -- Wrong type: getStream = .error .wrongType, same error on both sides
      simp only [hk, error_bind]

/-- The milliseconds step (with an explicit ms, not `*`) is unaffected by the command time:
it projects through `autoStep`'s layer unchanged. -/
theorem milliseconds_time_projection (now₁ now₂ : UInt64) (store : Store) (key : Key)
    (ms : UInt64) (fieldValue : Bytes × Bytes) (more : List (Bytes × Bytes))
    (noMkstream : Bool) :
    Generated.step now₁ store (.xadd key (.milliseconds ms) fieldValue more noMkstream) =
      Generated.step now₂ store (.xadd key (.milliseconds ms) fieldValue more noMkstream) := by
  rfl

end Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay
