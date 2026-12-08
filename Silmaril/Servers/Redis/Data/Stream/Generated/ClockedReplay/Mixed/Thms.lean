module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Limits Response Store)

/-- If `WireHistory.decode` succeeds on an argv, then `ClockedGenerated.decode`
returns `none`.

Proof: a successful `WireHistory.decode` requires the command name to be a
list/hash/set token, which is not the XADD token (`dispatch?
(Name.xadd.token) = none` by `decide`). -/
theorem decode_disjoint {argv : List Bytes}
    {request : WireHistory.Request}
    (h : WireHistory.decode argv = .ok request) :
    StreamArgv.ClockedGenerated.decode argv = none :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.decode_disjoint h

/-- `legacyStep` is total on list requests and returns the same result as
`Data.Lists.step`. -/
theorem legacyStep_list (limits : Limits) (store : Store)
    (request : Data.Lists.Request) :
    legacyStep limits store (WireHistory.ofList request) =
      some (Data.Lists.step limits store request) :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.legacyStep_list limits store request

/-- `legacyStep` success implies the full WireHistory relational step.

When the executable `legacyStep` succeeds, the `Data.AdmissibleHistory.atomic`
relation holds for the same request, reply and next store. This bridges the
deterministic functional step to the general relational specification. -/
theorem legacyStep_sound {limits : Limits} {store next : Store}
    {request : WireHistory.Request} {reply : Response}
    (h : legacyStep limits store request = some (reply, next)) :
    Data.AdmissibleHistory.atomic limits store request reply next :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.legacyStep_sound h

/-- Forward: executable `wireReplay` success implies `MixedTraceSpec`.

If `wireReplay` returns `some (replies, store₁, suffix)`, then the relational
`MixedTraceSpec` holds. The generated XADD steps carry exact functional equality;
the legacy steps carry the full `Data.AdmissibleHistory.atomic` relation.

This is the general forward relation covering all legacy families (lists, hashes,
sets). It does not form an iff with `MixedTraceSpec` because the relational
specification includes nondeterministic commands. -/
theorem wireReplay_forward {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (h : wireReplay limits store₀ bytes timestamps = some (replies, store₁, suffix)) :
    MixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.wireReplay_forward h

/-- `ListMixedTraceSpec` implies `wireReplay` succeeds.

Convenience corollary: follows from `listReplay_iff.mpr` composed with
`listReplay_agrees`. Useful when a `ListMixedTraceSpec` witness is in hand
and the caller needs `wireReplay` directly. -/
theorem wireReplay_list_complete {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (spec : ListMixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix) :
    wireReplay limits store₀ bytes timestamps = some (replies, store₁, suffix) :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.wireReplay_list_complete spec

/-- `isListRequest (ofList req) = some req` by definition. -/
theorem isListRequest_ofList (req : Data.Lists.Request) :
    isListRequest (WireHistory.ofList req) = some req :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.isListRequest_ofList req

/-- Unconditional iff: `listReplay` succeeds iff `ListMixedTraceSpec` holds.

Both directions use the same `ListMixedTraceSpec`. The forward direction
(mp) shows that every frame `listReplay` accepts is either a generated XADD
(functional `Generated.step`) or a list command (functional `Data.Lists.step`),
with no hidden executable equivalence. The backward direction (mpr) shows that
any `ListMixedTraceSpec` trace is accepted by `listReplay`. -/
theorem listReplay_iff {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes} :
    listReplay limits store₀ bytes timestamps = some (replies, store₁, suffix) ↔
    ListMixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.listReplay_iff

/-- When `listReplay` succeeds, `wireReplay` succeeds with the same result.

This bridges the unconditional `listReplay_iff` to the broad `wireReplay`:
any list-only trace that satisfies `ListMixedTraceSpec` also succeeds under
the full mixed replay (which additionally accepts hash and set commands). -/
theorem listReplay_agrees {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (h : listReplay limits store₀ bytes timestamps = some (replies, store₁, suffix)) :
    wireReplay limits store₀ bytes timestamps = some (replies, store₁, suffix) :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.listReplay_agrees h

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

end
