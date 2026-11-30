module

public import Silmaril.Science.GNSS.Defs

/-! # Checked code corrections and augmentation profiles -/

@[expose] public section

namespace Silmaril.Science.GNSS.Corrections

variable {Sat Clock First Second Reason : Type} {clock : Clock}

noncomputable section

/-- Half-open age window in a single continuous clock coordinate. -/
def withinAge (epoch now : Instant clock) (lifetimeSeconds : ℝ) : Bool :=
  decide (epoch.seconds ≤ now.seconds ∧ now.seconds - epoch.seconds < lifetimeSeconds)

/-- A signed code adjustment, with the evidence that identifies its source. -/
structure Adjustment (Source : Type) where
  meters : ℝ
  source : Source

def Adjustment.apply (adjustment : Adjustment First) (obs : Observation Sat clock) :
    Observation Sat clock :=
  { obs with pseudorangeMeters := obs.pseudorangeMeters + adjustment.meters }

/-- A rejected correction carries no adjusted observation. -/
abbrev Stage (Sat : Type) {Clock : Type} (clock : Clock) (Reason Source : Type) :=
  Observation Sat clock → Except Reason (Adjustment Source)

/-- Check and apply a stage, returning the adjusted observation with its provenance. -/
def Stage.apply (stage : Stage Sat clock Reason First) (obs : Observation Sat clock) :
    Except Reason (Observation Sat clock × First) :=
  (stage obs).map fun a => (a.apply obs, a.source)

/-- Run the second stage on the corrected observation. Keep both sources in execution order,
and propagate the first rejection without producing a partial adjustment. -/
def Stage.andThen (first : Stage Sat clock Reason First) (second : Stage Sat clock Reason Second) :
    Stage Sat clock Reason (First × Second) := fun obs => do
  let a ← first obs
  let b ← second (a.apply obs)
  return ⟨a.meters + b.meters, (a.source, b.source)⟩

namespace SLAS

/-- The GPS and QZSS entries of the L1S PRN mask. Their ranging PRNs are
respectively the zero-based mask indices plus 1 and plus 193 (Table 4.1.2-6). -/
inductive Satellite where
  | gps (index : Fin 64)
  | qzss (index : Fin 9)
  deriving DecidableEq

inductive CodeSignal where
  | l1ca
  | other
  deriving DecidableEq

/-- Identifies one decoded message in the receiver's capture. `receivedAt` is the
normalized epoch of completed reception, and `captureId` locates the frame in the capture. -/
structure MessageRef {Clock : Type} (clock : Clock) where
  l1sPrn : Nat
  receivedAt : Instant clock
  captureId : Nat

structure Mask {Clock : Type} (clock : Clock) where
  message : MessageRef clock
  iodp : Fin 4
  satellites : List Satellite

structure Issues {Clock : Type} (clock : Clock) where
  message : MessageRef clock
  iodp : Fin 4
  iodi : Fin 4
  selected : List Satellite
  iode : Satellite → Option (Fin 256)

structure DGPS {Clock : Type} (clock : Clock) where
  message : MessageRef clock
  iodp : Fin 4
  iodi : Fin 4
  station : Fin 64
  stationHealthy : Bool
  selected : List Satellite
  /-- Signed decoded PRC in units of 0.04 m. The value −2048 means unavailable. -/
  prc : Satellite → Option Int

structure Health {Clock : Type} (clock : Clock) where
  message : MessageRef clock
  healthy : Satellite → Option Bool

/-- The navigation issue and health actually used for this satellite's observation. -/
structure Navigation where
  iode : Fin 256
  healthy : Bool
  elevationDegrees : ℝ

structure Context {Clock : Type} (clock : Clock) where
  reception : Instant clock
  signal : CodeSignal
  l1sPrn : Nat
  station : Fin 64
  navigation : Satellite → Option Navigation
  /-- Upstream assessment of stream availability and outstanding exclusions for each SV.
  Missing history must map to false. -/
  historyClear : Satellite → Bool

/-- The MT48/49/51 snapshot for the selected stream, and available MT50 records. -/
structure Decoded {Clock : Type} (clock : Clock) where
  mask : Mask clock
  issues : Issues clock
  health : Health clock
  corrections : List (DGPS clock)

structure Source {Clock : Type} (clock : Clock) where
  mask : MessageRef clock
  issues : MessageRef clock
  correction : MessageRef clock
  health : MessageRef clock
  station : Fin 64
  target : Satellite
  iodp : Fin 4
  iodi : Fin 4
  iode : Fin 256

inductive Rejection where
  | unsupportedSignal | emissionAfterReception | missingData | ambiguousCorrection
  | sourceMismatch | outsideWindow | issueMismatch | maskMismatch
  | unhealthyOrSuppressed | belowElevation | unavailablePRC | malformedPRC
  deriving DecidableEq

/-- From the selected transmitter and station, choose the unique latest recorded MT50.
An equal latest reception time is ambiguous. Validation happens after selection. -/
def select (ctx : Context clock) (corrections : List (DGPS clock)) :
    Except Rejection (DGPS clock) :=
  let candidates := corrections.filter fun c =>
    c.message.l1sPrn == ctx.l1sPrn && c.station == ctx.station
  match candidates with
  | [] => .error .missingData
  | head :: tail =>
    let latest := tail.foldl
      (fun best c =>
        if best.message.receivedAt.seconds < c.message.receivedAt.seconds then c else best) head
    let tied := candidates.filter fun c =>
      decide (c.message.receivedAt.seconds = latest.message.receivedAt.seconds)
    if tied.length = 1 then .ok latest else .error .ambiguousCorrection

/-- Checked decoded L1S profile for one GPS/QZSS L1 C/A code observation. -/
def stage (ctx : Context clock) (decoded : Option (Decoded clock)) :
    Stage Satellite clock Rejection (Source clock) := fun obs => do
  unless ctx.signal == .l1ca do throw .unsupportedSignal
  unless obs.emission.seconds ≤ ctx.reception.seconds do throw .emissionAfterReception
  let some data := decoded | throw .missingData
  let c ← select ctx data.corrections
  let m := data.mask
  let i := data.issues
  let h := data.health
  let sv := obs.satellite
  unless [m.message, i.message, h.message].all (·.l1sPrn == ctx.l1sPrn) do
    throw .sourceMismatch
  unless withinAge m.message.receivedAt ctx.reception 60 &&
      withinAge i.message.receivedAt ctx.reception 60 &&
      withinAge c.message.receivedAt ctx.reception 60 &&
      withinAge h.message.receivedAt ctx.reception 30 do
    throw .outsideWindow
  unless m.iodp == i.iodp && i.iodp == c.iodp && i.iodi == c.iodi do
    throw .issueMismatch
  unless m.satellites.Nodup ∧ i.selected = c.selected ∧
      m.satellites.filter (· ∈ i.selected) = i.selected ∧ sv ∈ i.selected do
    throw .maskMismatch
  let some nav := ctx.navigation sv | throw .missingData
  let some iode := i.iode sv | throw .missingData
  unless nav.iode == iode do throw .issueMismatch
  unless ctx.historyClear sv && nav.healthy && c.stationHealthy && h.healthy sv == some true do
    throw .unhealthyOrSuppressed
  unless 5 < nav.elevationDegrees do throw .belowElevation
  let some units := c.prc sv | throw .unavailablePRC
  unless units != -2048 do throw .unavailablePRC
  unless -2048 ≤ units ∧ units < 2048 do throw .malformedPRC
  return ⟨(units : ℝ) / 25,
    ⟨m.message, i.message, c.message, h.message, c.station, sv, c.iodp, c.iodi, iode⟩⟩

end SLAS

namespace CLAS

inductive Component where
  | orbit
  | clock

/-- Nominal lifetimes of Compact SSR subtypes 2 and 3, using each message's own header epoch. -/
def fresh (component : Component) (epoch now : Instant clock) : Bool :=
  withinAge epoch now (match component with | .orbit => 60 | .clock => 10)

end CLAS

namespace EGNOS

inductive RangingSource where
  | gps
  | geo
  | other
  deriving DecidableEq

/-- Per-satellite input admission for issue 3.6 of the aviation service. The flags summarize
the receiver's upstream correction and integrity checks for this satellite. -/
def admitsCorrection (ranging : RangingSource) (correctionsUsable integrityUsable : Bool) : Bool :=
  ranging == .gps && correctionsUsable && integrityUsable

structure ProtectionLevels where
  horizontalMeters : ℝ
  verticalMeters : ℝ

/-- Strict APV-I protection-level gate. Missing levels and equality at either limit reject. -/
def admitsAPVI (levels : Option ProtectionLevels) : Bool :=
  match levels with
  | none => false
  | some pl => decide (0 ≤ pl.horizontalMeters ∧ pl.horizontalMeters < 40 ∧
      0 ≤ pl.verticalMeters ∧ pl.verticalMeters < 50)

/-- APV-I time-to-alert requirement from Table 7, in seconds. -/
def apviTimeToAlertSeconds : Nat := 10

end EGNOS

end

end Silmaril.Science.GNSS.Corrections
