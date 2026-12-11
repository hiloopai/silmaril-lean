# Civil GNSS platform and pin interfaces

## Observation contract

Import `Silmaril.Science.GNSS.Fix.Defs` to implement a backend and
`Silmaril.Science.GNSS.Fix.Thms` for the error laws. A `Backend` chooses an
acquisition effect, transport error and raw sample type. Acquisition can fail
before producing a sample. After acquisition, a pure validator produces a
`PartialFix` with separate position and time results. Either field can be
available while the other is missing, invalid, unsupported or reports no fix.
Keep per-platform metadata such as gpsd mode and status beside this shared
record.

Each accepted field pairs a value with its reference. `SpatialReference`
provides datum and frame identities, and each height carries its convention.
`TimeReference` provides the epoch, scale and source. Applications choose
identity types suitable for their reference systems and realizations. Absent
identities leave that aspect unestablished. An API path can identify the source
even when the physical clock is unknown.

An implementation can prove `Backend.Sound` against predicates over its raw
samples and accepted values. Those predicates describe what the implementation
validates, including when it can assign a reference. The soundness obligation
applies to accepted values. Completeness and retry policy belong to the
backend. Native decoding, ABI layout, device I/O and runtime clock behavior
are outside the demo.

The advertised accuracy types retain the estimate's units, spatial extent where
applicable and exact, approximate or unspecified reported confidence. They carry
no deterministic error claim. The `Allowance` of a `MetricFix.Within` hypothesis
bounds the Euclidean separation in metres and the absolute difference in seconds
from a separately supplied reference event.

## Error laws and demonstration

`PartialFix.normalize` needs application-supplied partial maps into the
existing receiver `Position` and `Instant` types. The position map must establish
a common Cartesian chart with the appropriate datum and height interpretation.
The time map must establish a common continuous scale and epoch using any
necessary leap or calibration information. The types preserve the chosen frame
and clock after conversion. If an input or conversion is unavailable, a complete
metric fix is unavailable. [Civil receiver](gnss.md) ·
[GNSS week and day tags](gnss-week-tags.md) · [Datetime architecture](datetime-architecture.md)

`readings_within` relates two normalized readings of the same reference event.
Given independent deterministic allowances for the readings, their position
separation and time-tag difference are bounded by the sums of the corresponding
allowances. The law uses the Euclidean triangle inequality in `Geometry3` and
the absolute-value triangle inequality on the common clock axis. The caller
establishes the two hypotheses, including event association.

`pulse_time_within` takes a time-grid epoch identified separately, the actual
time of the associated edge, and the host capture expressed on that same axis.
A bound of `alignment` seconds from edge to epoch and a bound of `capture`
seconds from capture to edge give a time-tag error of at most
`capture + alignment` seconds. Apply this only when the correspondence of
epoch, emitted edge and host capture is established. Alignment can depend on
receiver configuration and lock. The capture allowance must account for any
propagation, capture and clock-conversion error covered by the application.

The synthetic backend fixture validates a Cartesian reading and its separately
associated capture, proves its validation contract, normalizes both fields and
checks a three-second conditional bound from a one-second edge-alignment
allowance and a two-second capture allowance. A capture with missing association
leaves time unavailable. Acquisition failure remains a transport error.
[Checked fixture](../../../Silmaril/Science/GNSS/Fix/Tests.lean)

## Platform adapters

`Silmaril.Science.GNSS.Platform.Defs` instantiates `PartialFix` for three API
snapshots. Position adapters retain angular degrees, separate signed heights in
metres and any documented datum. Date adapters use the existing
`Numeric.Timestamp.TickUnit` for exact integer unit conversion to seconds since
1970-01-01. They retain the reporting source and leave the continuous clock scale
unestablished. These fields describe the API reports, including their validity
rules.

### gpsd 3.25, libgps API 14.0

- `GpsdFix` models selected fields from a successful libgps TPV read, together
  with the relevant `gps_data_t.set` indicators. Decode missing, NaN and infinite
  doubles as absent. The projection requires both finite coordinates, a supported
  2D or 3D mode and the corresponding set indicators. The pinned decoder can set
  `LATLON_SET` from longitude alone. A 3D mode and `ALTITUDE_SET` permit independent
  `altHAE` and `altMSL` values. The deprecated `altitude` field is undefined and
  omitted. A nonempty `datum` is a reported name, and the height tags retain the
  separate ellipsoid and MSL claims without choosing an ellipsoid or geoid model.
- `GpsdReport` carries mode and status independently, including the unknown
  status default and unrecognized codes. In this decoder `STATUS_SET` may accompany
  the default, and time-only or simulated status can coexist with no positional
  fix. The status enumeration follows libgps. It has no GGA quality projection.
- `eph` is a horizontal position-error estimate, `epv` a vertical estimate, and
  `ept` a timestamp-error estimate in seconds. Their confidence is unspecified.
  In the selected parser `HERR_SET` is based on `epx` and `epy`, so an `eph`
  estimate is read from its own finite value in the same successful TPV read.
  Axis-specific errors, velocity and ECEF fields are outside this profile.
- The date field is accepted with `TIME_SET`, nonzero integral seconds and
  normalized fractional nanoseconds. The pinned decoder uses nonzero seconds to
  set the flag. The date is a reported TPV value and may be inaccurate before
  the receiver knows its leap offset. The adapter models one read, with
  freshness, synchronization across reads, trust and time-scale conversion
  left to the application.

These rules use the release source at
`8501f01b257b226b9ad34190628e23838babadff`.
[gps.h](https://gitlab.com/gpsd/gpsd/-/blob/8501f01b257b226b9ad34190628e23838babadff/include/gps.h) ·
[libgps(3)](https://gitlab.com/gpsd/gpsd/-/blob/8501f01b257b226b9ad34190628e23838babadff/man/libgps.adoc) ·
[TPV documentation](https://gitlab.com/gpsd/gpsd/-/blob/8501f01b257b226b9ad34190628e23838babadff/man/gpsd_json.adoc) ·
[TPV decoder](https://gitlab.com/gpsd/gpsd/-/blob/8501f01b257b226b9ad34190628e23838babadff/libgps/libgps_json.c)

### Android 12, API 31

`AndroidLocation` represents a `LocationManager` location. The adapter checks the
matching `hasAltitude`, `hasAccuracy` or `hasVerticalAccuracy` gate before
accepting an optional getter value. In particular, an absent altitude and a
present altitude of zero have different projections. The altitude getter names
the WGS 84 ellipsoid. The coordinate getters describe angular units, so the
adapter keeps the horizontal datum unspecified. The horizontal radius and
vertical half interval each carry the API's 68% confidence interpretation.

`getTime()` supplies a UTC-epoch millisecond reading whose clock can depend on
the provider. `getElapsedRealtimeNanos()` supplies the same location's
since-boot monotonic reading, including deep sleep. The observer supplies a boot
identity shared only by readings from that boot on that device.
`BootReading.difference` accepts readings at the same identity. This profile
omits raw `GnssClock` fields, elapsed-time uncertainty, provider and mock
metadata, bearing and speed. [AOSP Location.java, android-12.0.0_r1, commit cebf5c06997b64f4e47a1611edb5f97044509d76](https://android.googlesource.com/platform/frameworks/base/+/cebf5c06997b64f4e47a1611edb5f97044509d76/location/java/android/location/Location.java)

### Apple iPhoneOS 17.0 SDK

`CLLocation` keeps the WGS 84 coordinate and both reported heights. The adapter
maps an invalid SDK coordinate to absence and a negative horizontal accuracy
invalidates the position projection. Horizontal accuracy is an uncertainty
radius with unspecified confidence. The SDK header marks negative vertical
accuracy as invalid. This profile follows Apple's DocC description, which
requires a positive value for both heights and describes the uncertainty as
an approximately 68% half interval.
The approximate MSL height retains its Core Location reference, for which Apple
documents EGM2008 as usual and a second geoid grid in rare cases. The
ellipsoidal height retains the WGS 84 reference. The date is the location's
`timestamp` read through `NSDate.timeIntervalSince1970`. Speed, course, source
metadata, floor and other SDKs are outside the snapshot.
[iPhoneOS17.0 SDK CLLocation.h](https://github.com/xybp888/iOS-SDKs/blob/4a48e5409f8ea6ac422c44d91b86fa0f8ae010ff/iPhoneOS17.0.sdk/System/Library/Frameworks/CoreLocation.framework/Headers/CLLocation.h) ·
[iPhoneOS17.0 SDK NSDate.h](https://github.com/xybp888/iOS-SDKs/blob/4a48e5409f8ea6ac422c44d91b86fa0f8ae010ff/iPhoneOS17.0.sdk/System/Library/Frameworks/Foundation.framework/Headers/NSDate.h) ·
[Apple horizontalAccuracy](https://developer.apple.com/documentation/corelocation/cllocation/horizontalaccuracy) ·
[Apple verticalAccuracy](https://developer.apple.com/documentation/corelocation/cllocation/verticalaccuracy) ·
[Apple altitude](https://developer.apple.com/documentation/corelocation/cllocation/altitude) ·
[Apple NSDate timeIntervalSince1970](https://developer.apple.com/documentation/foundation/nsdate/timeintervalsince1970)

## Pin profiles

Import `Silmaril.Science.GNSS.Hardware.Defs` for a `Profile` parameterized by
the implementation's mode, signal and operating-condition types. Directions
are relative to the receiver. `Profile.pin?` resolves a pad or header number.
`Profile.use?` resolves its normal role or a selected alternative. The
electrical lookup takes the same pin and mode plus operating conditions. It can
return a power range, digital thresholds or nominal logic families. A missing
electrical declaration leaves the limits unspecified. Each pin number and each
alternative on that pin should be unique. Optional UART, I²C and timepulse
declarations refer to the numbered pins and their normal roles. Check the
active roles when using pins in an alternative mode.

`Silmaril.Science.GNSS.Hardware.Profiles` contains the examples below. The
declarations describe pin functions, with cross-port configuration and analog
behavior left to the implementation. A `PulseOutput` has only electrical
signal parameters. The conditional `PulseCapture` contract above applies once
a caller supplies the separately identified epoch and the alignment and capture
evidence.

- **u-blox MAX-M10S-00B-01, ROM SPG 5.10.** The 18-pad module has UART TX/RX on
  pads 2/3 with default 9600 baud, 8N1 and no hardware flow control. The
  selectable rates in the model are the integration-manual table entries within
  the data-sheet TX range. The manual also lists 4800 baud, outside that TX
  range. SDA/SCL on 16/17 expose the Fast-mode peripheral, default 7-bit address
  0x42, up to 400 kHz, with up to 20 ms clock stretching. SCL is labelled input
  in the assignment table and can be pulled low for stretching. Selected
  antenna supervisor roles are available after reconfiguration of the relevant
  PIO and interface. TIMEPULSE on pad 4 defaults to 1 Hz and has configurable
  frequency. Pad 4 shares the startup safeboot function with pad 18 through the
  documented 1 kΩ connection. [Data sheet §§1.2, 3 and 5](https://content.u-blox.com/sites/default/files/MAX-M10S_DataSheet_UBX-20035208.pdf) ·
  [Integration manual §§2.1.6, 3.2 and 3.9](https://content.u-blox.com/sites/default/files/MAX-M10S_IntegrationManual_UBX-20053088.pdf)
- **MAX-M10S rails and logic.** The main supply, selectable I/O supply and
  optional backup supply have separate ranges. The steady-state rail check uses
  the data-sheet operating table's upper bound of VCC for V_IO. The UART RX
  calculation uses the selected V_IO, 630 mV low and 0.68 × V_IO high
  thresholds, and 0 to V_IO operating inputs. The UART TX bounds retain the
  corresponding ±2 mA test conditions. The fixture checks supplied host voltage
  ranges at RX. Power sequencing, transient limits, loading, pull-ups, signal
  integrity and UART timing compatibility remain outside that check.
  [Data sheet §4.2, tables 13 and 14](https://content.u-blox.com/sites/default/files/MAX-M10S_DataSheet_UBX-20035208.pdf) ·
  [Integration manual §4.1](https://content.u-blox.com/sites/default/files/MAX-M10S_IntegrationManual_UBX-20053088.pdf)
- **Adafruit Ultimate GPS v3, product 746 with FGPMMOPA6H.** The nine-pin JP1
  breakout header accepts 3–5 V VIN separately from its 3.3 V regulator output.
  Its level-shifted RX accepts the documented 3.3 V and 5 V logic families and
  TX is nominally 3.3 V. UART defaults to 9600 baud. The profile leaves framing,
  configured rates and numeric digital thresholds unspecified. PPS is on JP1
  pad 1, documented as high for 50–100 ms once per second. FIX is the LED
  indication on a different signal. EN is pulled high and grounding it disables
  the module. VBAT is optional. There is no I²C on this header. The model names
  the breakout silkscreen and uses the numbered board pads. RF and internal
  module pad details are outside the breakout profile.
  [Adafruit Pinouts, page revision 2025-07-23](https://learn.adafruit.com/adafruit-ultimate-gps/pinouts) ·
  [Eagle board at 70430c1240b49c1e054f1edee84ad0b5ec8ebe56](https://github.com/adafruit/Adafruit-Ultimate-GPS/blob/70430c1240b49c1e054f1edee84ad0b5ec8ebe56/Adafruit%20Ultimate%20GPS.brd) ·
  [Eagle schematic at the same commit](https://github.com/adafruit/Adafruit-Ultimate-GPS/blob/70430c1240b49c1e054f1edee84ad0b5ec8ebe56/Adafruit%20Ultimate%20GPS.sch)

Serial message decoding, pulse alignment and guarantees for a physical assembly
are outside these profiles.

## Source fingerprints

| Artifact | SHA-256 |
| --- | --- |
| u-blox UBX-20035208 R08, 2026-01-30, data sheet PDF | `e36d9c8585809c0dc486804d2634c66cd1888ad71af0f28ce0b830ffa8df6bec` |
| u-blox UBX-20053088 R05, 2026-04-28, integration manual PDF | `5a7510ef84f7e2757c57e362a25e3c16bcf8c80af5a4f70790c2e51032dbcd13` |
| Adafruit JP1 board XML | `c96754d8951fbebea9df1a92edbf44dfc95f798195e27a9ee84d290d72c33dac` |
| Adafruit PA6H schematic XML | `125b84473458b9d1cb98bf663840489c26e92cb14b46d8eea1fe84437719b988` |
| AOSP Location.java after base64 decoding | `6ba8e9069744dd8a1de0cf976933397087a570a1a3714f6d0f435f1c89814579` |
| iPhoneOS17.0 SDK CLLocation.h | `f4c613b2eb93a90c05b1d6dd496f703af7f86d6d0c515f03bfa4ce9013de44e9` |
| iPhoneOS17.0 SDK NSDate.h | `561c266833393b8bdb74a39b2f132b04b3d7b0dca3f813e73d8821b798288932` |
| [Apple altitude DocC JSON](https://developer.apple.com/tutorials/data/documentation/corelocation/cllocation/altitude.json) | `3bbf8a588d81ecc2bac78eca0cc3981b54285ec6d3f66b4d439037aa375c6c74` |
| [Apple horizontalAccuracy DocC JSON](https://developer.apple.com/tutorials/data/documentation/corelocation/cllocation/horizontalaccuracy.json) | `cf7966d59cf582dca4ddb95e586b5653df929395f4372f908a6ad1bc69b52679` |
| [Apple verticalAccuracy DocC JSON](https://developer.apple.com/tutorials/data/documentation/corelocation/cllocation/verticalaccuracy.json) | `b987fb2936143e084a5bb9f00929bc158a56b70f266a4da0725cda960b69d651` |
| [Apple NSDate timeIntervalSince1970 DocC JSON](https://developer.apple.com/tutorials/data/documentation/foundation/nsdate/timeintervalsince1970.json) | `14a03d1f881845244c992c194c5e4b7610eeee008d6d02b01f4381881836ff48` |

## Checks

```sh
lake build --wfail +Silmaril.Science.GNSS.Fix.Tests \
  +Silmaril.Science.GNSS.Platform.Tests +Silmaril.Science.GNSS.Hardware.Tests
make check CHECK_TARGETS='+Silmaril.Science.GNSS.Fix.Tests +Silmaril.Science.GNSS.Platform.Tests +Silmaril.Science.GNSS.Hardware.Tests'
```
