module

public import Silmaril.Formats.Compression.Lossless.Analysis.Ratio.Thms
public import Silmaril.Formats.Compression.Lossless.Analysis.Count.Thms

/-! # Analysis of lossless codes

Separate from the foundational root, and Mathlib-free:

- `Ratio`: per-encoding ratios `stored.length / measure x` as `Option Rat`
  (`none` exactly at measure zero), the `Size` default measure, and
  cross-multiplied bounds that keep "every encoding" (`AllWithin`) apart from
  "some encoding" (`SomeWithin`);
- `Count`: finite counting. Lawfulness makes encodings of distinct plaintexts
  distinct, so length-bounded coverage of `N` plaintexts needs
  `N ≤ Σ_{k ≤ m} 256 ^ k`, and no lawful code shortens every length-`n` string. -/
