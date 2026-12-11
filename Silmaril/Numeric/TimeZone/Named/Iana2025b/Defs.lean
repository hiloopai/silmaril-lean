module

public import Silmaril.Numeric.TimeZone.Named.Defs

/-! # IANA 2025b New York transition excerpt

The whole-second rows cover `[2025-01-01, 2026-01-01)` in nominal UTC.
See `docs/projects/numerics/time-zone-rules.md` for the source archive hash and reproduction.
-/

@[expose] public section

namespace Silmaril.Numeric.TimeZone.Iana2025b

/-- The initial offset and both transitions for `America/New_York` in 2025. -/
def newYork2025 : NamedZone where
  name := "America/New_York"
  start := ⟨1735689600⟩
  stop := ⟨1767225600⟩
  initialOffsetSeconds := -18000
  transitions := [⟨⟨1741503600⟩, -14400⟩, ⟨⟨1762063200⟩, -18000⟩]
  ordered := by decide +kernel

end Silmaril.Numeric.TimeZone.Iana2025b
