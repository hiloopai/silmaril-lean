module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Defs
import Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

abbrev Limits := Silmaril.Servers.Redis.Data.Limits
abbrev Response := Silmaril.Servers.Redis.Data.Response
abbrev Store := Silmaril.Servers.Redis.Data.Store
abbrev Bytes := Silmaril.Servers.Redis.Bytes

open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed
  (Classified classifyArgv MixedTraceSpec ListMixedTraceSpec
   legacyStep decodeStep wireReplay concretize extractExact
   isListRequest listDecodeStep listReplay)

/-! ## Name disjointness: WireHistory and ClockedGenerated never both claim the same argv -/

/-- If `WireHistory.decode` succeeds on an argv, then `ClockedGenerated.decode`
returns `none`. Proof: a successful `WireHistory.decode` requires the command
name to be a list/hash/set token, which is not the XADD token
(`dispatch? (Name.xadd.token) = none` by `decide`). -/
theorem decode_disjoint {argv : List Bytes} {request : Silmaril.Servers.Redis.WireHistory.Request}
    (h : Silmaril.Servers.Redis.WireHistory.decode argv = .ok request) :
    Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.decode argv = none := by
  cases argv with
  | nil => simp [Silmaril.Servers.Redis.WireHistory.decode] at h
  | cons word args =>
    simp only [Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.decode]
    -- After unfolding, goal has: if foldName word = Name.xadd.token then decodeArgs args else none
    -- We show the condition is false
    simp only [Silmaril.Servers.Redis.WireHistory.decode] at h
    have hd : Silmaril.Servers.Redis.WireHistory.dispatch?
        (Silmaril.Servers.Redis.foldName word) ≠ none := by
      split at h <;> simp_all
    have hx : Silmaril.Servers.Redis.WireHistory.dispatch?
        (Silmaril.Servers.Redis.StreamArgv.Name.xadd.token) = none := by decide
    split
    · next heq => exact absurd (heq ▸ hx) hd
    · rfl

/-! ## Concretize and legacyStep on list requests -/

/-- `concretize (exactReply reply) = some reply` for all responses. -/
theorem concretize_exactReply (reply : Response) :
    concretize (Silmaril.Servers.Redis.WireHistory.exactReply reply) = some reply := by
  unfold Silmaril.Servers.Redis.WireHistory.exactReply concretize
  cases reply <;> rfl

/-- `legacyStep` is total on list requests and returns the same result as
`Data.Lists.step`. -/
theorem legacyStep_list (limits : Limits) (store : Store)
    (request : Silmaril.Servers.Redis.Data.Lists.Request) :
    legacyStep limits store (Silmaril.Servers.Redis.WireHistory.ofList request) =
      some (Silmaril.Servers.Redis.Data.Lists.step limits store request) := by
  unfold legacyStep
  rw [Silmaril.Servers.Redis.WireHistory.stepWith_ofList]
  simp only [Option.map]
  cases hstep : Silmaril.Servers.Redis.Data.Lists.step limits store request with
  | mk response next =>
    simp only
    rw [concretize_exactReply]

/-! ## legacyStep soundness -/

theorem legacyStep_sound {limits : Limits} {store next : Store}
    {request : Silmaril.Servers.Redis.WireHistory.Request} {reply : Response}
    (h : legacyStep limits store request = some (reply, next)) :
    Silmaril.Servers.Redis.Data.AdmissibleHistory.atomic limits store request reply next := by
  rw [← Silmaril.Servers.Redis.WireHistory.observedStep_eq]
  unfold legacyStep at h
  match hw : Silmaril.Servers.Redis.WireHistory.stepWith limits store request [] with
  | none => simp [hw] at h
  | some (spec, store') =>
    simp [hw, bind, Option.bind] at h
    unfold concretize at h
    match spec with
    | .error err =>
      simp [Option.map] at h
      obtain ⟨hrep, hst⟩ := h
      subst hst
      exact ⟨[], Except.error err, hw, by subst hrep; rfl⟩
    | .ok replySpec =>
      simp at h
      match hx : extractExact replySpec with
      | none => simp [hx] at h
      | some reply' =>
        simp [hx, Option.map] at h
        obtain ⟨hrep, hst⟩ := h
        subst hst
        cases replySpec with
        | exact expected =>
          simp [extractExact] at hx; subst hx
          exact ⟨[], Except.ok (Silmaril.Servers.Redis.Data.Hash.ReplySpec.exact expected),
            hw, by subst hrep; rfl⟩
        | permutation => simp [extractExact] at hx
        | randomField => simp [extractExact] at hx
        | sample => simp [extractExact] at hx

/-! ## Forward: wireReplay → MixedTraceSpec -/

theorem wireReplay_forward {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (h : wireReplay limits store₀ bytes timestamps = some (replies, store₁, suffix)) :
    MixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix := by
  induction timestamps generalizing store₀ bytes replies with
  | nil =>
    simp [wireReplay] at h
    obtain ⟨hreplies, hstore, hbytes⟩ := h
    subst hreplies; subst hstore; subst hbytes
    exact .nil store₀ bytes
  | cons now rest ih =>
    simp [wireReplay, bind, Option.bind] at h
    match hstep : decodeStep limits now store₀ bytes with
    | none => simp [hstep] at h
    | some (reply, next, restBytes) =>
      simp [hstep] at h
      match hrec : wireReplay limits next restBytes rest with
      | none => simp [hrec, bind, Option.bind] at h
      | some (tailReplies, final, remaining) =>
        simp [hrec] at h
        obtain ⟨hreplies, hfinal, hremaining⟩ := h
        subst hreplies; subst hfinal; subst hremaining
        have tailSpec := ih hrec
        unfold decodeStep at hstep
        match hread : Silmaril.Servers.Redis.Wire.readFrame bytes with
        | Except.error _ => simp [hread] at hstep
        | Except.ok (argv, frameRest) =>
          simp [hread] at hstep
          obtain ⟨wire, hframe, hbytes⟩ :=
            (Silmaril.Servers.Redis.Wire.readFrame_iff bytes argv frameRest).mp hread
          unfold classifyArgv at hstep
          match hdec_gen : Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.decode argv with
          | some (.ok cmd) =>
            simp [hdec_gen] at hstep
            obtain ⟨hreply, hnext, hrest⟩ := hstep
            subst hreply; subst hnext; subst hrest
            exact .xadd ⟨wire, argv, hframe, hbytes, hdec_gen⟩ rfl tailSpec
          | some (.error _) => simp [hdec_gen] at hstep
          | none =>
            simp [hdec_gen] at hstep
            match hdec_leg : Silmaril.Servers.Redis.WireHistory.decode argv with
            | .ok request =>
              match hleg : legacyStep limits store₀ request with
              | some (legReply, legNext) =>
                simp [hdec_leg, hleg] at hstep
                obtain ⟨hreply, hnext, hrest⟩ := hstep
                subst hreply; subst hnext; subst hrest
                exact .legacy ⟨wire, argv, hframe, hbytes, hdec_gen, hdec_leg⟩
                  (legacyStep_sound hleg) tailSpec
              | none => simp [hdec_leg, hleg] at hstep
            | .error _ => simp [hdec_leg] at hstep

/-! ## Backward: ListMixedTraceSpec → wireReplay -/

theorem wireReplay_list_complete {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (spec : ListMixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix) :
    wireReplay limits store₀ bytes timestamps = some (replies, store₁, suffix) := by
  induction spec with
  | nil => simp [wireReplay]
  | xadd hframe hstep _ ih =>
    obtain ⟨wire, argv, hwire, hbytes, hdec⟩ := hframe
    have hread : Silmaril.Servers.Redis.Wire.readFrame _ = .ok (argv, _) :=
      hbytes ▸ (Silmaril.Servers.Redis.Wire.readFrame_iff _ _ _).mpr ⟨wire, hwire, rfl⟩
    rw [show _ = wire ++ _ from hbytes]
    simp only [wireReplay, bind, Option.bind, decodeStep, hbytes ▸ hread, classifyArgv, hdec,
      hstep, ih, Pure.pure]
  | list hframe hstep _ ih =>
    obtain ⟨wire, argv, hwire, hbytes, hdec_wh⟩ := hframe
    have hread : Silmaril.Servers.Redis.Wire.readFrame _ = .ok (argv, _) :=
      hbytes ▸ (Silmaril.Servers.Redis.Wire.readFrame_iff _ _ _).mpr ⟨wire, hwire, rfl⟩
    have hdec_none := decode_disjoint hdec_wh
    rw [show _ = wire ++ _ from hbytes]
    simp only [wireReplay, bind, Option.bind, decodeStep, hbytes ▸ hread, classifyArgv,
      hdec_none, hdec_wh, legacyStep_list, hstep, ih, Pure.pure]

/-! ## isListRequest lemma -/

/-- `isListRequest (ofList req) = some req` by definition. -/
theorem isListRequest_ofList (req : Silmaril.Servers.Redis.Data.Lists.Request) :
    isListRequest (Silmaril.Servers.Redis.WireHistory.ofList req) = some req := rfl

/-! ## listReplay forward: listReplay → ListMixedTraceSpec -/

theorem listReplay_list_forward {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (h : listReplay limits store₀ bytes timestamps = some (replies, store₁, suffix)) :
    ListMixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix := by
  induction timestamps generalizing store₀ bytes replies with
  | nil =>
    simp [listReplay] at h
    obtain ⟨hreplies, hstore, hbytes⟩ := h
    subst hreplies; subst hstore; subst hbytes
    exact .nil store₀ bytes
  | cons now rest ih =>
    simp [listReplay, bind, Option.bind] at h
    match hstep : listDecodeStep limits now store₀ bytes with
    | none => simp [hstep] at h
    | some (reply, next, restBytes) =>
      simp [hstep] at h
      match hrec : listReplay limits next restBytes rest with
      | none => simp [hrec, bind, Option.bind] at h
      | some (tailReplies, final, remaining) =>
        simp [hrec] at h
        obtain ⟨hreplies, hfinal, hremaining⟩ := h
        subst hreplies; subst hfinal; subst hremaining
        have tailSpec := ih hrec
        unfold listDecodeStep at hstep
        match hread : Silmaril.Servers.Redis.Wire.readFrame bytes with
        | Except.error _ => simp [hread] at hstep
        | Except.ok (argv, frameRest) =>
          simp [hread] at hstep
          obtain ⟨wire, hframe, hbytes⟩ :=
            (Silmaril.Servers.Redis.Wire.readFrame_iff bytes argv frameRest).mp hread
          unfold classifyArgv at hstep
          match hdec_gen : Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.decode argv with
          | some (.ok cmd) =>
            simp [hdec_gen] at hstep
            obtain ⟨hreply, hnext, hrest⟩ := hstep
            subst hreply; subst hnext; subst hrest
            exact .xadd ⟨wire, argv, hframe, hbytes, hdec_gen⟩ rfl tailSpec
          | some (.error _) => simp [hdec_gen] at hstep
          | none =>
            simp [hdec_gen] at hstep
            match hdec_leg : Silmaril.Servers.Redis.WireHistory.decode argv with
            | .ok request =>
              simp [hdec_leg] at hstep
              match hlist : isListRequest request with
              | some listReq =>
                simp [hlist] at hstep
                obtain ⟨hreply, hnext, hrest⟩ := hstep
                subst hreply; subst hnext; subst hrest
                -- Show WireHistory.decode argv = .ok (ofList listReq)
                -- isListRequest request = some listReq means request = ofList listReq
                have hreq : request = Silmaril.Servers.Redis.WireHistory.ofList listReq := by
                  unfold isListRequest at hlist
                  cases request with
                  | inr _ => simp at hlist
                  | inl inner =>
                    cases inner with
                    | inr _ => simp at hlist
                    | inl inner2 =>
                      cases inner2 with
                      | inr _ => simp at hlist
                      | inl lr => simp at hlist; subst hlist; rfl
                exact .list ⟨wire, argv, hframe, hbytes, hreq ▸ hdec_leg⟩ rfl tailSpec
              | none => simp [hlist] at hstep
            | .error _ => simp [hdec_leg] at hstep

/-! ## listReplay backward: ListMixedTraceSpec → listReplay -/

theorem listReplay_list_backward {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (spec : ListMixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix) :
    listReplay limits store₀ bytes timestamps = some (replies, store₁, suffix) := by
  induction spec with
  | nil => simp [listReplay]
  | xadd hframe hstep _ ih =>
    obtain ⟨wire, argv, hwire, hbytes, hdec⟩ := hframe
    have hread : Silmaril.Servers.Redis.Wire.readFrame _ = .ok (argv, _) :=
      hbytes ▸ (Silmaril.Servers.Redis.Wire.readFrame_iff _ _ _).mpr ⟨wire, hwire, rfl⟩
    rw [show _ = wire ++ _ from hbytes]
    simp only [listReplay, bind, Option.bind, listDecodeStep, hbytes ▸ hread, classifyArgv, hdec,
      hstep, ih, Pure.pure]
  | list hframe hstep _ ih =>
    obtain ⟨wire, argv, hwire, hbytes, hdec_wh⟩ := hframe
    have hread : Silmaril.Servers.Redis.Wire.readFrame _ = .ok (argv, _) :=
      hbytes ▸ (Silmaril.Servers.Redis.Wire.readFrame_iff _ _ _).mpr ⟨wire, hwire, rfl⟩
    have hdec_none := decode_disjoint hdec_wh
    rw [show _ = wire ++ _ from hbytes]
    simp only [listReplay, bind, Option.bind, listDecodeStep, hbytes ▸ hread, classifyArgv,
      hdec_none, hdec_wh, isListRequest_ofList, hstep, ih, Pure.pure]

/-! ## Unconditional iff: listReplay ↔ ListMixedTraceSpec -/

theorem listReplay_iff {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes} :
    listReplay limits store₀ bytes timestamps = some (replies, store₁, suffix) ↔
    ListMixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix :=
  ⟨listReplay_list_forward, listReplay_list_backward⟩

/-! ## Agreement: listReplay success implies wireReplay success -/

/-- When `listReplay` succeeds, `wireReplay` succeeds with the same result.
This bridges the unconditional list-only iff to the broad `wireReplay`. -/
theorem listReplay_agrees {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (h : listReplay limits store₀ bytes timestamps = some (replies, store₁, suffix)) :
    wireReplay limits store₀ bytes timestamps = some (replies, store₁, suffix) :=
  wireReplay_list_complete (listReplay_list_forward h)

end Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

end
