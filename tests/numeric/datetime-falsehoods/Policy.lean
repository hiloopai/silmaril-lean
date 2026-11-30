module

public import Silmaril.Numeric.TimeZone.Thms
public import Silmaril.Numeric.TimeZone.Named.Thms
public import Silmaril.Numeric.TimeZone.Database.Thms

/-! # Deployed time policy

The source pins, coordinate conventions, and row mapping are in `Policy.md`.
-/

@[expose] public section

namespace DatetimeFalsehoods.Policy

open Silmaril.Numeric.TimeZone Silmaril.Numeric.Timestamp

abbrev UnixSeconds := Ticks .utcInstant .second
abbrev WallSeconds := Ticks .localReading .second

def utc (seconds : Int) : UnixTime := (⟨seconds⟩ : UnixSeconds).denote
def wall (seconds : Int) : WallTime := (⟨seconds⟩ : WallSeconds).denote

def jan1 : UnixSeconds := ⟨1735689600⟩
def jan2 : UnixSeconds := ⟨1735776000⟩

def gmt : NamedZone := ⟨"Etc/GMT", jan1, jan2, 0, [], by decide +kernel⟩
def utcZone : NamedZone := ⟨"Etc/UTC", jan1, jan2, 0, [], by decide +kernel⟩
def kathmandu : NamedZone :=
  ⟨"Asia/Kathmandu", jan1, jan2, 20700, [], by decide +kernel⟩

/-! ## Configured wall readings (F08–F10, F18) -/

/-- Changing contexts preserves every observed wall coordinate, including availability. -/
def SameWallReading (left right : NamedZone) : Prop :=
  ∀ instant : UnixTime, left.toLocal? instant = right.toLocal? instant

theorem gmt_utc_sameWallReading : SameWallReading gmt utcZone := by
  intro instant
  rfl

theorem gmt_kathmandu_observations :
    gmt.rules.offsetAt? jan1.denote = some (Offset.ofSeconds 0) ∧
    kathmandu.rules.offsetAt? jan1.denote = some (Offset.ofSeconds 20700) ∧
    gmt.toLocal? jan1 = some (wall 1735689600) ∧
    kathmandu.toLocal? jan1 = some (wall 1735710300) := by
  decide +kernel

theorem gmt_kathmandu_not_sameWallReading : ¬ SameWallReading gmt kathmandu := by
  intro same
  exact (by decide +kernel : gmt.toLocal? jan1.denote ≠ kathmandu.toLocal? jan1.denote)
    (same jan1.denote)

theorem utc_kathmandu_not_sameWallReading : ¬ SameWallReading utcZone kathmandu := by
  intro same
  exact gmt_kathmandu_not_sameWallReading fun instant =>
    (gmt_utc_sameWallReading instant).trans (same instant)

/-- A deployment can choose production and test configurations separately. -/
inductive RunMode where
  | production
  | test

def beforeRedeploy : RunMode → NamedZone
  | .production => utcZone
  | .test => utcZone

def afterRedeploy : RunMode → NamedZone
  | .production => kathmandu
  | .test => utcZone

theorem redeploy_changesProductionReading :
    ¬ SameWallReading (beforeRedeploy .production) (afterRedeploy .production) :=
  utc_kathmandu_not_sameWallReading

theorem redeploy_preservesTestReading :
    SameWallReading (beforeRedeploy .test) (afterRedeploy .test) := by
  intro instant
  rfl

/-! ## Snapshot revisions, horizons, and notice (M02, M03, M64) -/

/-- Two supplied snapshots return the same result for this request. -/
def SameQueryResult {α : Type} (left right : Database) (request : Database.Query α) : Prop :=
  (left.query request).result = (right.query request).result

theorem sameQueryResult_of_matchesTrace {α : Type} (left right : Database) :
    ∀ request : Database.Query α, right.MatchesTrace (left.query request).trace →
      SameQueryResult left right request := by
  intro request agreement
  exact congrArg Database.Observation.result (Database.query_eq_of_matchesTrace agreement).symm

/-- The lookup found a record and the reported wall coordinate is covered. -/
def AnswersLocal (db : Database) (request : Database.Query (Option WallTime)) : Prop :=
  ∃ reading, (db.query request).result = .ok (some reading)

def beirutStart : UnixSeconds := ⟨1679616000⟩
def oldCut : UnixSeconds := ⟨1679781600⟩
def delayedCut : UnixSeconds := ⟨1682028000⟩
def april1 : UnixSeconds := ⟨1680307200⟩
def beirutStop : UnixSeconds := ⟨1682121600⟩

def beirut2023b : NamedZone :=
  ⟨"Asia/Beirut", beirutStart, beirutStop, 7200, [⟨delayedCut, 10800⟩], by decide +kernel⟩

def beirut2023c : NamedZone :=
  ⟨"Asia/Beirut", beirutStart, beirutStop, 7200, [⟨oldCut, 10800⟩], by decide +kernel⟩

def beirutSnapshot (zone : NamedZone) : Database := ⟨fun
  | "Asia/Beirut" => some (.zone zone)
  | _ => none⟩

def beirutQuery (instant : UnixSeconds) : Database.Query (Option WallTime) :=
  ⟨"Asia/Beirut", 0, .toLocal instant⟩

def release2023b : UnixSeconds := ⟨1679626238⟩
def release2023c : UnixSeconds := ⟨1680032534⟩

theorem beirut_releases_beforeQuery :
    release2023b.ticks < april1.ticks ∧ release2023c.ticks < april1.ticks := by
  decide +kernel

theorem beirut_revision_observations :
    ((beirutSnapshot beirut2023b).query (beirutQuery april1)).result =
      .ok (some (wall (april1.ticks + 7200))) ∧
    ((beirutSnapshot beirut2023c).query (beirutQuery april1)).result =
      .ok (some (wall (april1.ticks + 10800))) := by
  constructor <;> cbv

theorem beirut_revision_offsets :
    beirut2023b.rules.offsetAt? april1.denote = some (Offset.ofSeconds 7200) ∧
    beirut2023c.rules.offsetAt? april1.denote = some (Offset.ofSeconds 10800) := by
  decide +kernel

theorem beirut_revision_not_sameQueryResult :
    ¬ SameQueryResult (beirutSnapshot beirut2023b) (beirutSnapshot beirut2023c)
      (beirutQuery april1) := by
  unfold SameQueryResult
  rw [beirut_revision_observations.1, beirut_revision_observations.2]
  change ¬ Except.ok (some (wall 1680314400)) =
    (Except.ok (some (wall 1680318000)) : Except Database.LookupError (Option WallTime))
  intro impossible
  have different : wall 1680314400 ≠ wall 1680318000 := by decide +kernel
  exact different (Option.some.inj (Except.ok.inj impossible))

/-- Supplying an unrelated record preserves all Beirut queries in the one-record model. -/
theorem beirut_sameQueryResult_of_unrelated_record (zone : NamedZone) (instant : UnixSeconds) :
    SameQueryResult (beirutSnapshot zone)
      ((beirutSnapshot zone).union ⟨fun key => if key = "Etc/GMT" then some (.zone gmt) else none⟩)
      (beirutQuery instant) := by
  apply sameQueryResult_of_matchesTrace
  have trace : ((beirutSnapshot zone).query (beirutQuery instant)).trace =
      [⟨"Asia/Beirut", some (.zone zone)⟩] := by cbv
  rw [trace]
  intro read member
  obtain rfl := List.mem_singleton.mp member
  cbv

private theorem answersLocal_of_zone_result {db : Database} {request : Database.Query (Option WallTime)}
    {zone : NamedZone} {instant : UnixSeconds}
    (result : (db.query request).result = .ok (zone.toLocal? instant)) :
    AnswersLocal db request ↔ zone.Supports instant := by
  unfold AnswersLocal
  rw [← NamedZone.toLocal_isSome_iff, result]
  cases zone.toLocal? instant <;> simp

theorem beirut_answersLocal_iff (zone : NamedZone) (instant : UnixSeconds) :
    AnswersLocal (beirutSnapshot zone) (beirutQuery instant) ↔ zone.Supports instant :=
  answersLocal_of_zone_result (by cbv)

theorem beirut_outsideSupport :
    ((beirutSnapshot beirut2023c).query (beirutQuery beirutStop)).result = .ok none ∧
    ¬ AnswersLocal (beirutSnapshot beirut2023c) (beirutQuery beirutStop) := by
  refine ⟨by cbv, ?_⟩
  rw [beirut_answersLocal_iff]
  change ¬ (_ ∧ beirutStop.denote.ticks < beirutStop.denote.ticks)
  exact fun h => Int.lt_irrefl _ h.2

/-- An intentionally truncated deployment of 2023b's data. -/
def beirutShort2023b : NamedZone :=
  ⟨"Asia/Beirut", beirutStart, april1, 7200, [], by decide +kernel⟩

theorem shortSnapshot_cannotAnswerLater :
    ((beirutSnapshot beirutShort2023b).query (beirutQuery april1)).result = .ok none ∧
    ¬ AnswersLocal (beirutSnapshot beirutShort2023b) (beirutQuery april1) ∧
    AnswersLocal (beirutSnapshot beirut2023c) (beirutQuery april1) := by
  refine ⟨by cbv, ?_, ?_⟩
  · rw [beirut_answersLocal_iff]
    change ¬ (_ ∧ april1.denote.ticks < april1.denote.ticks)
    exact fun h => Int.lt_irrefl _ h.2
  · exact ⟨_, beirut_revision_observations.2⟩

/-- A single offset reproduces the lookup at every supported instant. -/
def HasStaticOffset (rules : Rules) : Prop :=
  ∃ offset, ∀ instant : UnixTime, rules.Supports instant → rules.offsetAt? instant = some offset

theorem fixed_hasStaticOffset (offset : Offset) : HasStaticOffset (.fixed offset) :=
  ⟨offset, fun _ _ => rfl⟩

private theorem not_hasStaticOffset_of_offsets {rules : Rules} {first second : UnixTime}
    {left right : Offset} (firstActual : rules.offsetAt? first = some left)
    (secondActual : rules.offsetAt? second = some right) (different : left ≠ right) :
    ¬ HasStaticOffset rules := by
  rintro ⟨offset, lookup⟩
  have supported {instant : UnixTime} {actualOffset : Offset}
      (actual : rules.offsetAt? instant = some actualOffset) : rules.Supports instant :=
    Rules.offsetAt_isSome_iff.mp (by rw [actual]; rfl)
  have leftEq := Option.some.inj (firstActual.symm.trans (lookup first (supported firstActual)))
  have rightEq := Option.some.inj (secondActual.symm.trans (lookup second (supported secondActual)))
  exact different (leftEq.trans rightEq.symm)

-- Relative to a zero-offset reference, the effective offset is the same number.
theorem beirut_2023b_predictsChangingOffset : ¬ HasStaticOffset beirut2023b.rules := by
  apply not_hasStaticOffset_of_offsets (first := april1.denote) (second := delayedCut.denote)
    (left := Offset.ofSeconds 7200) (right := Offset.ofSeconds 10800)
  · exact beirut_revision_offsets.1
  · decide +kernel
  · decide +kernel

/-- Notice uses a release timestamp and the previously scheduled cut, in nominal seconds. -/
def NoticeAtLeast (minimum : Nat) (release previousCut : UnixSeconds) : Prop :=
  (minimum : Int) ≤ previousCut.ticks - release.ticks

theorem weeklyNotice_of_eightDayPublication :
    ∀ cut : UnixSeconds, NoticeAtLeast (7 * 86400) ⟨cut.ticks - 8 * 86400⟩ cut := by
  intro cut
  change (604800 : Int) ≤ cut.ticks - (cut.ticks - 691200)
  omega

theorem beirut_notice_under_week :
    oldCut.ticks - release2023b.ticks = 155362 ∧
    ¬ NoticeAtLeast (7 * 86400) release2023b oldCut := by
  unfold NoticeAtLeast
  decide +kernel

/-! ## Public holiday intervals (M26) -/

/-- Half-open interval in nominal local seconds, with day boundaries at multiples of 86400. -/
structure HolidayInterval where
  start : Int
  stop : Int

def HolidayInterval.Includes (holiday : HolidayInterval) (second : Int) : Prop :=
  holiday.start ≤ second ∧ second < holiday.stop

def HolidayInterval.WholeCivilDays (holiday : HolidayInterval) : Prop :=
  holiday.start % 86400 = 0 ∧ holiday.stop % 86400 = 0 ∧ holiday.start < holiday.stop

theorem wholeCivilDays_atMidnights :
    ∀ day : Int, HolidayInterval.WholeCivilDays ⟨day * 86400, (day + 1) * 86400⟩ := by
  intro day
  exact ⟨Int.mul_emod_left _ _, Int.mul_emod_left _ _, by dsimp; omega⟩

def saChristmasEve : HolidayInterval := ⟨19 * 3600, 24 * 3600⟩

theorem sa_christmasEve_partDay :
    saChristmasEve.stop - saChristmasEve.start = 5 * 3600 ∧
    (saChristmasEve.stop - saChristmasEve.start) % 86400 ≠ 0 ∧
    ¬ saChristmasEve.Includes (19 * 3600 - 1) ∧
    saChristmasEve.Includes (19 * 3600) ∧
    saChristmasEve.Includes (24 * 3600 - 1) ∧
    ¬ saChristmasEve.Includes (24 * 3600) ∧
    ¬ saChristmasEve.WholeCivilDays := by
  unfold HolidayInterval.Includes HolidayInterval.WholeCivilDays
  decide +kernel

/-! ## Conversion and naive parsing (M61) -/

/-- Conversion starts with an instant. Naive parsing starts with decoded local fields. -/
inductive StackOperation where
  | convert (instant : UnixTime)
  | parseNaive (fields : WallTime)

def StackOperation.inputTicks : StackOperation → Int
  | .convert instant => instant.ticks
  | .parseNaive fields => fields.ticks

structure StackReading where
  fields : WallTime
  offset : Option Offset
  deriving DecidableEq

def runStack (rules : Rules) : StackOperation → Option StackReading
  | .convert instant =>
    (rules.offsetAt? instant).map fun offset => ⟨offset.toLocal instant, some offset⟩
  | .parseNaive fields => some ⟨fields, none⟩

/-- The operation succeeds and changes the displayed field coordinate. -/
def AdjustsFields (rules : Rules) (operation : StackOperation) : Prop :=
  ∃ reading, runStack rules operation = some reading ∧ reading.fields.ticks ≠ operation.inputTicks

theorem fixedConversion_adjusts (offset : Offset) (nonzero : offset.nanoseconds ≠ 0) :
    ∀ instant : UnixTime, AdjustsFields (.fixed offset) (.convert instant) := by
  intro instant
  refine ⟨⟨offset.toLocal instant, some offset⟩, rfl, ?_⟩
  change instant.ticks + offset.nanoseconds ≠ instant.ticks
  omega

theorem naiveParse_preservesFields (rules : Rules) (fields : WallTime) :
    runStack rules (.parseNaive fields) = some ⟨fields, none⟩ ∧
    ¬ AdjustsFields rules (.parseNaive fields) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨reading, equation, changed⟩
  change some (⟨fields, none⟩ : StackReading) = some reading at equation
  cases Option.some.inj equation
  exact changed rfl

theorem fixedZero_neverAdjusts :
    ∀ operation, ¬ AdjustsFields (.fixed (Offset.ofSeconds 0)) operation := by
  intro operation
  cases operation with
  | parseNaive fields => exact (naiveParse_preservesFields _ fields).2
  | convert instant =>
    rintro ⟨reading, equation, changed⟩
    change some (⟨(Offset.ofSeconds 0).toLocal instant, some (Offset.ofSeconds 0)⟩ :
      StackReading) = some reading at equation
    cases Option.some.inj equation
    exact changed (Int.add_zero _)

theorem kathmanduStack_observations :
    runStack kathmandu.rules (.convert jan1.denote) =
      some ⟨wall 1735710300, some (Offset.ofSeconds 20700)⟩ ∧
    AdjustsFields kathmandu.rules (.convert jan1.denote) ∧
    runStack kathmandu.rules (.parseNaive (wall 1735689600)) =
      some ⟨wall 1735689600, none⟩ ∧
    ¬ AdjustsFields kathmandu.rules (.parseNaive (wall 1735689600)) := by
  have converted : runStack kathmandu.rules (.convert jan1.denote) =
      some ⟨wall 1735710300, some (Offset.ofSeconds 20700)⟩ := by decide +kernel
  exact ⟨converted, ⟨_, converted, by decide +kernel⟩, naiveParse_preservesFields _ _⟩

theorem kathmanduStack_not_always_adjusts :
    ¬ ∀ operation, AdjustsFields kathmandu.rules operation :=
  fun always => kathmanduStack_observations.2.2.2 (always (.parseNaive (wall 1735689600)))

theorem kathmanduStack_not_never_adjusts :
    ¬ ∀ operation, ¬ AdjustsFields kathmandu.rules operation :=
  fun never => never (.convert jan1.denote) kathmanduStack_observations.2.1

/-! ## Single-site scheduling and table maintenance (M62–M64) -/

def springCut : UnixSeconds := ⟨1741503600⟩
def newYork : NamedZone :=
  ⟨"America/New_York", jan1, ⟨1767225600⟩, -18000,
    [⟨springCut, -14400⟩, ⟨⟨1762063200⟩, -18000⟩], by decide +kernel⟩

def appointment : WallSeconds := ⟨1762047000⟩

def AtMostOneOccurrence (rules : Rules) : Prop :=
  ∀ reading : WallTime, (rules.candidates reading).length ≤ 1

def OccurrenceChoiceIndependent (rules : Rules) : Prop :=
  ∀ reading : WallTime, rules.resolve? reading .earliest = rules.resolve? reading .latest

theorem fixed_atMostOneOccurrence (offset : Offset) : AtMostOneOccurrence (.fixed offset) := by
  intro reading
  exact Nat.le_refl 1

theorem fixed_occurrenceChoiceIndependent (offset : Offset) :
    OccurrenceChoiceIndependent (.fixed offset) := by
  intro reading
  rfl

theorem newYork_appointment_observations :
    newYork.resolveLocal appointment = .ambiguous (utc 1762061400) (utc 1762065000) [] ∧
    newYork.rules.resolve? appointment.denote .earliest = some (utc 1762061400) ∧
    newYork.rules.resolve? appointment.denote .latest = some (utc 1762065000) ∧
    newYork.rules.resolve? appointment.denote .unique = none := by
  decide +kernel

theorem newYork_appointment_multipleOccurrences : ¬ AtMostOneOccurrence newYork.rules := by
  intro unique
  have count := unique appointment.denote
  rw [← NamedZone.resolveLocal_candidates, newYork_appointment_observations.1] at count
  exact (by decide +kernel : ¬ 2 ≤ 1) count

theorem newYork_appointment_needsOccurrenceChoice :
    ¬ OccurrenceChoiceIndependent newYork.rules := by
  intro same
  have equal := same appointment.denote
  rw [newYork_appointment_observations.2.1, newYork_appointment_observations.2.2.1] at equal
  exact (by decide +kernel : utc 1762061400 ≠ utc 1762065000) (Option.some.inj equal)

theorem newYork_hasNoStaticOffset : ¬ HasStaticOffset newYork.rules := by
  apply not_hasStaticOffset_of_offsets (first := jan1.denote) (second := springCut.denote)
    (left := Offset.ofSeconds (-18000)) (right := Offset.ofSeconds (-14400))
  all_goals decide +kernel

def aliasOnly : Database := ⟨fun
  | "US/Eastern" => some (.alias "America/New_York")
  | _ => none⟩

def withAliasTarget : Database := aliasOnly.union ⟨fun
  | "America/New_York" => some (.zone newYork)
  | _ => none⟩

def easternQuery (instant : UnixSeconds) : Database.Query (Option WallTime) :=
  ⟨"US/Eastern", 1, .toLocal instant⟩

theorem alias_answersLocal_iff (instant : UnixSeconds) :
    AnswersLocal withAliasTarget (easternQuery instant) ↔ newYork.Supports instant :=
  answersLocal_of_zone_result (by cbv)

theorem alias_target_missing (instant : UnixSeconds) :
    aliasOnly.query (easternQuery instant) =
      ⟨[⟨"US/Eastern", some (.alias "America/New_York")⟩, ⟨"America/New_York", none⟩],
        .error (.missingTarget "America/New_York")⟩ ∧
    ¬ AnswersLocal aliasOnly (easternQuery instant) := by
  have missing : aliasOnly.query (easternQuery instant) =
      ⟨[⟨"US/Eastern", some (.alias "America/New_York")⟩, ⟨"America/New_York", none⟩],
        .error (.missingTarget "America/New_York")⟩ := by cbv
  refine ⟨missing, ?_⟩
  rintro ⟨reading, impossible⟩
  rw [missing] at impossible
  cases impossible

/-! ## Locality keys (M71, M72) -/

/-- The observed value factors through the information retained in the key. -/
def Determines {α κ β : Type} (key : α → κ) (observed : α → β) : Prop :=
  ∃ lookup : κ → β, ∀ place, lookup (key place) = observed place

theorem Determines.eq_of_key_eq {α κ β : Type} {key : α → κ} {observed : α → β}
    (determines : Determines key observed) {left right : α} (sameKey : key left = key right) :
    observed left = observed right := by
  obtain ⟨lookup, hit⟩ := determines
  rw [← hit left, ← hit right, sameKey]

theorem determines_of_decode {α κ β : Type} (key : α → κ) (decode : κ → α)
    (roundtrip : ∀ place, decode (key place) = place) (observed : α → β) :
    Determines key observed :=
  ⟨observed ∘ decode, fun place => congrArg observed (roundtrip place)⟩

inductive Jurisdiction where
  | eastern
  | central
  | pacific
  deriving DecidableEq

def chicago : NamedZone := ⟨"America/Chicago", jan1, jan2, -21600, [], by decide +kernel⟩
def losAngeles : NamedZone :=
  ⟨"America/Los_Angeles", jan1, jan2, -28800, [], by decide +kernel⟩

def jurisdictionZone : Jurisdiction → NamedZone
  | .eastern => newYork
  | .central => chicago
  | .pacific => losAngeles

def observedOffset (jurisdiction : Jurisdiction) : Option Offset :=
  (jurisdictionZone jurisdiction).rules.offsetAt? jan1.denote

/-- A toy one-zone state and a second one-zone state, each with two localities. -/
theorem state_determines_in_oneZoneModel :
    Determines (fun place : Bool × Bool => place.1)
      (fun place => if place.1 then Jurisdiction.eastern else .central) :=
  ⟨fun state => if state then .eastern else .central, fun _ => rfl⟩

inductive Locality where
  | miami
  | pensacola
  | portlandMaine
  | portlandOregon

def Locality.state : Locality → String
  | .miami | .pensacola => "Florida"
  | .portlandMaine => "Maine"
  | .portlandOregon => "Oregon"

def Locality.city : Locality → String
  | .miami => "Miami"
  | .pensacola => "Pensacola"
  | .portlandMaine | .portlandOregon => "Portland"

def Locality.jurisdiction : Locality → Jurisdiction
  | .miami | .portlandMaine => .eastern
  | .pensacola => .central
  | .portlandOregon => .pacific

def Locality.offset (place : Locality) : Option Offset :=
  observedOffset place.jurisdiction

theorem locality_offset_observations :
    Locality.miami.offset = some (Offset.ofSeconds (-18000)) ∧
    Locality.pensacola.offset = some (Offset.ofSeconds (-21600)) ∧
    Locality.portlandMaine.offset = some (Offset.ofSeconds (-18000)) ∧
    Locality.portlandOregon.offset = some (Offset.ofSeconds (-28800)) := by
  decide +kernel

theorem florida_state_doesNotDetermine :
    ¬ Determines Locality.state Locality.jurisdiction ∧
    ¬ Determines Locality.state Locality.offset := by
  constructor
  · intro lookup
    exact (by decide +kernel : Locality.miami.jurisdiction ≠ Locality.pensacola.jurisdiction)
      (lookup.eq_of_key_eq rfl)
  · intro lookup
    exact (by decide +kernel : Locality.miami.offset ≠ Locality.pensacola.offset)
      (lookup.eq_of_key_eq rfl)

def sampleCity (first : Bool) : String :=
  if first then "City A" else "City B"

theorem city_determines_in_uniqueNameModel :
    Determines sampleCity (fun first => if first then Jurisdiction.eastern else .pacific) := by
  apply determines_of_decode sampleCity (· == "City A")
  intro place
  cases place <;> rfl

theorem portland_city_doesNotDetermine :
    ¬ Determines Locality.city Locality.jurisdiction ∧
    ¬ Determines Locality.city Locality.offset := by
  constructor
  · intro lookup
    exact (by decide +kernel : Locality.portlandMaine.jurisdiction ≠ Locality.portlandOregon.jurisdiction)
      (lookup.eq_of_key_eq rfl)
  · intro lookup
    exact (by decide +kernel : Locality.portlandMaine.offset ≠ Locality.portlandOregon.offset)
      (lookup.eq_of_key_eq rfl)

def localityKey (place : Locality) : String × String := (place.city, place.state)

def decodeLocality : String × String → Locality
  | ("Pensacola", "Florida") => .pensacola
  | ("Portland", "Maine") => .portlandMaine
  | ("Portland", "Oregon") => .portlandOregon
  | _ => .miami

theorem qualifiedLocality_determines {β : Type} (observed : Locality → β) :
    Determines localityKey observed := by
  apply determines_of_decode localityKey decodeLocality
  intro place
  cases place <;> rfl

end DatetimeFalsehoods.Policy
